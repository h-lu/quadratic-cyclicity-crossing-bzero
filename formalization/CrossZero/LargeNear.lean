module

public import CrossZero.LargeAction

@[expose] public section

/-! Uniform error and passage domains on compact subsets of
|b₁| < 2, allowing m and y to tend independently to zero. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n : ℕ} {y c M : ℝ} {p : Settings}

def largeEntry (x : Zoom) := x.1*(x.2.1.m*x.2.2)
def largeBase (c : ℝ) (x : Zoom) := largePart c x + largeLog c x.1 x.2.1.m x.2.2

lemma largeEntry_eq (x : Zoom) : largeEntry x = (zoom x).1.m*x.2.2 := by
  simp [largeEntry,zoom,mul_assoc]

def LargePositive (x : Zoom) :=
  0 < x.1 ∧ 0 < x.2.1.m ∧ 0 < x.2.2 ∧ x.2.1.g = 1

lemma Chart.large_near (b : Chart (outer M) n) (hc : 0 < c) (hM : 1 ≤ M)
    (h0 : ‖atLimit p.a p.k‖ < M) (hd : p.δ = 0) (hm : p.m = 0)
    (hb : |p.b| < 2) (y : ℝ) :
    ∃ C > 0, ∀ᶠ x : Zoom in 𝓝 (0,p,y), LargePositive x →
      largeEntry x ∈ Ioo (0:ℝ) 1 ∧ allowed b c (zoom x).1 (largeEntry x) 1 ∧
      |(c*x.1)^2*b.cost c (zoom x).1 (largeEntry x) 1 - largeBase c x| ≤ C * |x.2.1.δ| := by
  let ρ := (2-|p.b|)/4
  have hρ : 0 < ρ := by unfold ρ;linarith
  have hβ : |p.b| < 2-2*ρ := by unfold ρ;linarith
  obtain ⟨C,hC,δ,hδ,he⟩ := b.uniform_error (isCompact_closedBall _ _) hc hρ
  have hp : ContinuousAt (fun x : Zoom => ‖(zoom x).1‖) (0,p,y) :=
    (zoom_c (s := 1)).continuous.continuousAt.fst.norm
  have hΔ : ContinuousAt (fun x : Zoom => |x.2.1.δ|) (0,p,y) := by unfold Settings.δ;fun_prop
  have hB : ContinuousAt (fun x : Zoom => |x.2.1.b|) (0,p,y) := by unfold Settings.b;fun_prop
  have hv : ContinuousAt (fun x : Zoom => x.2.1.m) (0,p,y) := by unfold Settings.m;fun_prop
  have hu : ContinuousAt (fun x : Zoom => x.2.1.m*x.2.2) (0,p,y) := by unfold Settings.m;fun_prop
  have h1 : ‖(zoom (0,p,y)).1‖ < M := by rw [zoom_zero hd];exact h0
  refine ⟨C,hC,?_⟩
  filter_upwards [hp.eventually (gt_mem_nhds h1),
    hΔ.eventually (gt_mem_nhds (show |p.δ| < δ by simpa [hd] using hδ)),
    hB.eventually (gt_mem_nhds hβ),hv.eventually (gt_mem_nhds (by simp [hm] : p.m < 1)),
    hu.eventually (gt_mem_nhds (by simp [hm] : p.m*y < 1)),
    continuousAt_fst.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
    with x hk h₁ h₂ h₃ h₄ h₅ hh
  rcases x with ⟨r,q,t⟩
  rcases hh with ⟨hr,hq,ht,hg⟩
  have hr' : r ∈ Ioc (0:ℝ) 1 := ⟨hr,h₅.le⟩
  have hz : q.m*t ∈ Ioc (0:ℝ) 1 := ⟨mul_pos hq ht,h₄.le⟩
  have hl : r*(q.m*t) ∈ Ioo (0:ℝ) 1 :=
    ⟨mul_pos hr hz.1,(mul_le_of_le_one_right hr.le hz.2).trans_lt h₅⟩
  have hq' : 0 < (q.stretch r).m := mul_pos hr hq
  have hl' : (q.stretch r).m ≤ r := mul_le_of_le_one_right hr.le h₃.le
  obtain ⟨ha,hc'⟩ := he r (q.stretch r) (r*(q.m*t)) hq' hl' h₁.le ⟨hl.1,hl.2.le⟩
    (fun u hu => interior_subset (inner M (ray_inner hM hk.le hq'
      (Icc_subset_Icc_left hl.1.le hu)))) (fun u _ => scaled_margin u r hg h₂.le)
  refine ⟨hl,ha,?_⟩
  dsimp only [largeEntry,largeBase,zoom]
  rw [b.large_split c hg (h₂.trans (by linarith)) hq hr' hz,add_sub_cancel_left]
  exact hc'

end CrossZero.Horizontal
