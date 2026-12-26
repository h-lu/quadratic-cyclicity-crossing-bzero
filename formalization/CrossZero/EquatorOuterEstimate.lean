module

public import CrossZero.EquatorOuterDomain

@[expose] public section

/-! On the interior large chart the smooth cost differs from
the true comparison by O(|δ|), uniformly in both small scales. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {N : ℕ}
    {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}
open Center
variable {A G α k : ℝ}
open Peak (twist untwist twist_c twist_zero twist_cancel)
variable {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {ρ : ι → ℝ} {j r β : ℝ}
variable (f g)

lemma large_far (a : ℝ) (hβ : |β| < 2) : Far (large a β) := ⟨rfl,rfl,rfl,hβ⟩

lemma estimate (hM : Fits M a 1) (hβ : |β| < 2) :
    ∃ C > 0, ∀ᶠ z in 𝓝 (ray a β), Outer c z →
      |measure c z - fine f g z| ≤ C*|z.2.1.δ| := by
  obtain ⟨_,_,_,A,hA,ha⟩ := f.large_at hM (large_far a hβ) rfl rfl
  obtain ⟨_,_,_,B,hB,hb⟩ := g.large_at hM.neg (large_far (-a) (by rwa [abs_neg] : |-β| < 2)) rfl rfl
  have hu := (g.Y_t (-β)).comp (rev_t a β)
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [(f.Y_t β).eventually ha,hu.eventually hb,
    outer_paths f g β,measure_eq f g β] with z hx hy hp he ho
  obtain ⟨hl,hr⟩ := hp ho
  have hh := ho.1
  have h₁ := (hx ⟨hh.1,hh.2.1,hl.2.2.1,hh.2.2.2⟩).slope
  have h₂ := (hy ⟨hh.1,hh.2.1,hr.2.2.1,hh.2.2.2⟩).slope
  have h₃ : gapCost f g z =
      w.adjustedSlope c v (g.Y (revZ z)) - w.adjustedSlope c v (f.Y z) :=
    (w.subtract w c z.1 v z.2.1 hl.2.2.1 hr.2.2.1).2
  change |w.adjustedSlope c v (g.Y (revZ z))-w.largeSlope c (fixedV v) (g.Y (revZ z))| ≤
    B*|-z.2.1.δ| at h₂
  rw [abs_neg] at h₂
  rw [he ho,h₃,fine,correction,Leg.smoothCost,Leg.smoothCost]
  have hs := (abs_sub _ _).trans (add_le_add h₂ h₁)
  rw [add_comm A,add_mul]
  convert hs using 2 <;> first | rfl | ring

lemma ray_fine (hm : f.U = g.U) (hM : Fits M a 1) (ha : a = 0) (hβ : |β| < 2)
    (ht : Tendsto (fun i => untwist (Z i) (ρ i)) F (𝓝 (ray 0 1)))
    (hρ : Tendsto ρ F (𝓝 β)) (hp : ∀ᶠ i in F, ρ i ≠ 0) :
    Tendsto (fun i => fine f g (Z i)/ρ i) F (𝓝 (-Real.pi/Real.sqrt (4-β^2))) := by
  subst a
  have hc : ContinuousAt (fun t : ℝ => -Real.pi/Real.sqrt (4-t^2)) β := by
    fun_prop (disch := exact (Real.sqrt_pos_of_pos (Horizontal.gap_pos hβ)).ne')
  refine ray_limit (D := fine f g) (C := fun t => -Real.pi/Real.sqrt (4-t^2)) ht hρ hp ?_ (fun _ => fine_zero f g hm) hc ?_
  · rw [zero_mul,one_mul]
    exact (fine_c f g hM (large_far 0 hβ) rfl rfl).of_le (by norm_num)
  filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds hβ)] with t ht'
  rw [zero_mul,one_mul]
  exact fine_axis f g hm ht'

lemma ray_measure (hm : f.U = g.U) (hM : Fits M a 1) (ha : a = 0) (hβ : |β| < 2)
    (hz : Tendsto Z F (𝓝 (ray a β)))
    (ht : Tendsto (fun i => untwist (Z i) (ρ i)) F (𝓝 (ray 0 1)))
    (hρ : Tendsto ρ F (𝓝 β)) (hp : ∀ᶠ i in F, ρ i ≠ 0)
    (hd : Tendsto (fun i => (Z i).2.1.δ/ρ i) F (𝓝 0))
    (hv : ∀ᶠ i in F, Outer c (Z i)) :
    Tendsto (fun i => measure c (Z i)/ρ i) F (𝓝 (-Real.pi/Real.sqrt (4-β^2))) := by
  obtain ⟨A,_,he⟩ := estimate f g hM hβ
  have hh := hd.abs.const_mul A
  rw [abs_zero,mul_zero] at hh
  apply tendsto_error (ray_fine f g hm hM ha hβ ht hρ hp) hh
  filter_upwards [hz.eventually he,hv] with i hi hv'
  rw [← sub_div,abs_div,abs_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hi hv') (abs_nonneg _)

end CrossZero.UpperArc.Equator
