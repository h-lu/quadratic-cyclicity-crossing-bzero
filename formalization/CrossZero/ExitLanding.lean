module

public import CrossZero.OutgoingSection

@[expose] public section

/-! The first bottom hit depends positively on transverse displacement
and on the vertical drift of the moving separatrix. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

variable {d U : ℝ} {c : Form d}
namespace Exit
variable (e : Exit c U)

def floor (_e : Exit c U) (z : Params × ℝ) := L (c.mark U z)
def B (p : Params) := e.floor (p,0)

lemma floorC : ContDiffAt ℝ 10 e.floor (ref d,0) := by
  have hc := (L_regular c.small_d e.upper).1
  rw [← e.base] at hc
  exact contDiffAt_const.add (((hc.of_le (by simp)).comp _ (f := c.mark U) e.smooth).snd.snd)

lemma BC : ContDiffAt ℝ 10 e.B (ref d) :=
  e.floorC.comp _ (f := fun p => (p,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)

include e in
lemma first : ∀ᶠ z in 𝓝 (ref d,(0:ℝ)), Clear z.1.field (c.leave U z) := by
  have h := (L_regular c.small_d e.upper).2.2
  rw [← e.base] at h
  exact e.smooth.continuousAt.eventually h

lemma on_line : ∀ᶠ p in 𝓝 (ref d), p.δ = 0 → e.B p = 0 := by
  have ht : ContinuousAt (fun p => (p,(0:ℝ))) (ref d) := by fun_prop
  filter_upwards [ht.eventually e.first,ht.eventually e.exact_q] with p h he hδ
  exact (L_sign (z := c.mark U (p,0)) h (he hδ)).1 hδ

lemma B0 : e.B (ref d) = 0 := e.on_line.self_of_nhds rfl

def flatMark (_e : Exit c U) (z : Params × ℝ) : Mark := ((c.mark U z).1,0)
def flat (z : Params × ℝ) := L (e.flatMark z)

lemma split :
    ∃ A : Params × ℝ → ℝ, 0 < A (ref d,0) ∧ ContDiffAt ℝ 1 A (ref d,0) ∧
      ContDiffAt ℝ 1 e.flat (ref d,0) ∧
      ∀ᶠ z in 𝓝 (ref d,(0:ℝ)), e.floor z = e.flat z + (c.mark U z).2 * A z ∧
        (z.1.δ = 0 → e.flat z = 0) ∧ (0 ≤ z.1.δ → 0 ≤ e.flat z) := by
  obtain ⟨hc,_,he⟩ := L_regular c.small_d e.upper
  have hl : ContDiffAt ℝ 2 L ((ref d,U-rad d),0) :=
    contDiffAt_const.add ((hc.of_le (by simp)).snd.snd)
  obtain ⟨A,hA,ha,hg⟩ := factor_last (n := 0) hl
  have hp := hA.symm ▸ L_pos c.small_d e.upper
  have hm : ContDiffAt ℝ 1 e.flatMark (ref d,0) :=
    (e.smooth.fst.of_le (by norm_num)).prodMk contDiffAt_const
  have eq : e.flatMark (ref d,0) = ((ref d,U-rad d),0) := by simp [flatMark,e.base]
  rw [← eq] at hl he
  rw [← e.base] at hp ha hg
  refine ⟨A ∘ c.mark U,hp,ha.comp _ (f := c.mark U) (e.smooth.of_le (by norm_num)),
    (hl.of_le (by norm_num)).comp _ (f := e.flatMark) hm,?_⟩
  filter_upwards [hm.continuousAt.eventually he,e.smooth.continuousAt.eventually hg] with z hz hz'
  exact ⟨hz',L_sign (z := e.flatMark z) hz rfl⟩

lemma floor_pos : 0 < lastD e.floor (ref d,0) := by
  obtain ⟨A,hp,ha,_,he⟩ := e.split
  have ht : ContinuousAt (fun w => (ref d,w)) (0:ℝ) := by fun_prop
  have heq : (fun w => e.floor (ref d,w)) =ᶠ[𝓝 0] (fun w => w*A (ref d,w)) := by
    filter_upwards [ht.eventually he,ht.eventually e.exact_q] with w hw hn
    rw [hw.1,hw.2.1 rfl,hn rfl,zero_add]
  have hd : HasDerivAt (fun w => e.floor (ref d,w)) (A (ref d,0)) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ heq
    exact ((hasDerivAt_id' (0:ℝ)).mul (partial_last (n := 1)
      (by decide) ha)).congr_deriv (by simp)
  exact hp.trans_eq hd.deriv.symm

lemma drift_pos : 0 < deltaD e.B d := by
  obtain ⟨A,hp,ha,hf,he⟩ := e.split
  let l := fun v : ℝ => (drift d v,(0:ℝ))
  have hl : DifferentiableAt ℝ l 0 :=
    ((drift_smooth (n := 1) d).differentiable one_ne_zero _).prodMk
      (by fun_prop)
  have ht : Tendsto l (𝓝 0) (𝓝 (ref d,0)) := hl.continuousAt
  let b := e.flat ∘ l
  have hb : DifferentiableAt ℝ b 0 :=
    (hf.differentiableAt one_ne_zero).comp 0 (f := l) hl
  have hb0 : b 0 = 0 := he.self_of_nhds.2.1 rfl
  have hm : 0 ≤ deriv b 0 := by
    by_contra! h'
    obtain ⟨v,hh,hs,hv⟩ := (((Chords.signs_of_deriv_neg hb.hasDerivAt h').2).and
      (((ht.eventually he).filter_mono nhdsWithin_le_nhds).and
        (show ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < v from self_mem_nhdsWithin))).exists
    rw [hb0] at hh
    exact hh.not_ge (hs.2.2 hv.le)
  have hc : DifferentiableAt ℝ (A ∘ l) 0 :=
    (ha.differentiableAt one_ne_zero).comp 0 (f := l) hl
  let g := fun v => c.height (U,v)
  have hg : DifferentiableAt ℝ g 0 :=
    (e.smooth.snd.differentiableAt (by norm_num)).comp _ (f := l) hl
  have hg0 : g 0 = 0 := congrArg Prod.snd e.base
  have heq : (fun v => e.B (drift d v)) =ᶠ[𝓝 0] b + g * (A ∘ l) :=
    (ht.eventually he).mono fun _ h => h.1
  have hd := (hb.hasDerivAt.add (hg.hasDerivAt.mul hc.hasDerivAt)).congr_of_eventuallyEq heq
  rw [deltaD, hd.deriv, hg0, zero_mul, add_zero]
  exact add_pos_of_nonneg_of_pos hm (mul_pos e.speed hp)

end Exit
end CrossZero.Saddle
