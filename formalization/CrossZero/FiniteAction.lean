module

public import CrossZero.OrdinaryAction

@[expose] public section

/-! Ordinary finite turns, H=h. Subtract the common scale-dependent
constant. What remains is exactly smooth at zero drift. At nonzero
drift there is an explicit uniform O(|δ|) addition. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n : ℕ} {K : Set BasePoint} {r y c M : ℝ} {p : Settings}

def finiteLog (r y : ℝ) := Real.log (r+1)-Real.log y-Real.log (1+y)

def commonLog (c r : ℝ) := 2*(c*r)^2*Real.log r

def finitePart (c : ℝ) (x : Zoom) :=
  ordinaryValue x.2 - initial x.2.1 x.1 - (c*x.1)^2*finiteLog x.1 x.2.2

@[simp] lemma finitePart_zero (c : ℝ) (x : Foot) :
    finitePart c (0,x) = ordinaryValue x := by simp [finitePart,initial]

lemma finitePart_c (c : ℝ) (h : Ordinary p y) (n : ℕ) :
    ContDiffAt ℝ n (finitePart c) (0,p,y) := by
  have hv := (h.smooth n).comp ((0:ℝ),p,y) (f := Prod.snd) contDiffAt_snd
  have hi := (initial_zero_c n p).comp ((0:ℝ),p,y)
    (f := fun x : Zoom => (x.2.1,x.1)) (contDiffAt_snd.fst.prodMk contDiffAt_fst)
  have hy := h.1
  have hl : ContDiffAt ℝ n (fun x : Zoom => finiteLog x.1 x.2.2) (0,p,y) := by
    unfold finiteLog
    fun_prop (disch := dsimp;linarith)
  exact (hv.sub hi).sub (((contDiffAt_const.mul contDiffAt_fst).pow 2).mul hl)

lemma commonLog_c (c : ℝ) : Continuous (commonLog c) := by
  have he : commonLog c = fun r => (2*c^2*r)*(r*Real.log r) := by
    ext r;unfold commonLog;ring
  rw [he]
  exact (show Continuous (fun r : ℝ => 2*c^2*r) by fun_prop).mul Real.continuous_mul_log

lemma finite_logs (hm : p.m = 1) (hr : 0 < r) (hy : 0 < y) :
    logarithms (p.stretch r) (r*y) = finiteLog r y - 2*Real.log r := by
  rw [logarithms,Settings.stretch_m,hm,mul_one,← mul_one_add,
    Real.log_mul hr.ne' hy.ne',Real.log_mul hr.ne' (by positivity : 1+y ≠ 0),finiteLog]
  ring

namespace Chart
variable (b : Chart K n)

lemma finite_split (c : ℝ) (hm : p.m = 1) (hr : 0 < r) (hl : r*y ≤ 1) (ho : Ordinary p y) :
    (c*r)^2*b.cost c (p.stretch r) (r*y) 1 =
    finitePart c (r,p,y)+commonLog c r+b.error c r (p.stretch r) (r*y) := by
  rw [error,initial_action hr ho.1 hl ho.2,finite_logs hm hr ho.1]
  dsimp only [finitePart,ordinaryValue,commonLog]
  ring

lemma finite_near (b : Chart (outer M) n) (hc : 0 < c) (hM : 1 ≤ M)
    (h0 : ‖atLimit p.a p.k‖ < M) (hd : p.δ = 0) (ho : Ordinary p y) :
    ∃ C > 0, ∀ᶠ x : Zoom in 𝓝 (0,p,y), 0 < x.1 → x.2.1.m = 1 →
      x.1*x.2.2 ∈ Ioo (0:ℝ) 1 ∧ allowed b c (x.2.1.stretch x.1) (x.1*x.2.2) 1 ∧
      |(c*x.1)^2*b.cost c (x.2.1.stretch x.1) (x.1*x.2.2) 1 -
        (finitePart c x+commonLog c x.1)| ≤ C * |x.2.1.δ| := by
  obtain ⟨ρ,hρ,hs⟩ := ho.strong
  obtain ⟨C,hC,δ,hδ,he⟩ := b.uniform_error (isCompact_closedBall _ _) hc hρ
  have hp : ContinuousAt (fun x : Zoom => ‖(zoom x).1‖) (0,p,y) :=
    (zoom_c (s := 1)).continuous.continuousAt.fst.norm
  have hΔ : ContinuousAt (fun x : Zoom => |x.2.1.δ|) (0,p,y) := by unfold Settings.δ;fun_prop
  have hu : ContinuousAt (fun x : Zoom => x.1*x.2.2) (0,p,y) := by fun_prop
  have h1 : ‖(zoom (0,p,y)).1‖ < M := by rw [zoom_zero hd];exact h0
  refine ⟨C,hC,?_⟩
  filter_upwards [hp.eventually (gt_mem_nhds h1),
    hΔ.eventually (gt_mem_nhds (show |p.δ| < δ by simpa [hd] using hδ)),
    continuousAt_snd.eventually hs,hu.eventually (gt_mem_nhds (by simp : 0*y < 1))] with x hm h₁ h₂ h₃ hr h4
  rcases x with ⟨r,q,t⟩
  change Strong ρ q t at h₂
  change q.m = 1 at h4
  have hlo : r*t ∈ Ioo (0:ℝ) 1 := ⟨mul_pos hr h₂.1,h₃⟩
  have hq : (q.stretch r).m = r := by simp [h4]
  have hq' : 0 < (q.stretch r).m := hq.symm ▸ hr
  obtain ⟨ha,hb⟩ := he r (q.stretch r) (r*t) hq' hq.le h₁.le ⟨hlo.1,hlo.2.le⟩
    (fun u hu => interior_subset (inner M (ray_inner hM hm.le hq'
      (Icc_subset_Icc_left hlo.1.le hu)))) (h₂.lower hr)
  refine ⟨hlo,ha,?_⟩
  dsimp only
  rw [b.finite_split c h4 hr hlo.2.le (h₂.ordinary hρ),add_sub_cancel_left]
  exact hb

end Chart
end CrossZero.Horizontal
