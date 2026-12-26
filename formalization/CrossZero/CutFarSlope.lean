module

public import CrossZero.CutStop

@[expose] public section

/-! At the larger scale the b coefficient vanishes in the
limiting numerator. Its smallness is relative even for a→0.
No strict discriminant inequality is needed. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {a k T T' b g β : ℝ} {ι : Type*} {F : Filter ι} {p : ι → Params}
    {h u u' L : ι → ℝ}

namespace Far
variable {N : ℕ} {v c M B : ℝ} {X : ι → Data}
  {e : Chart (outer M) (2+1)} {w : Weight e (N+1)}

theorem sym_slope (hM : Fits M 0 k) (f : Side w c v 0 k T) (g : Side w c v (-(0:ℝ)) k T)
    (ht : Tendsto X F (𝓝 (ref 0 k β T))) (hm : ∀ᶠ i in F, cone (X i))
    (ha : ∀ᶠ i in F, 0 < (X i).1.1.2)
    (hb : Tendsto (fun i => (X i).1.2/(X i).1.1.2) F (𝓝 B))
    (hd : Tendsto (fun i => (X i).2/(X i).1.1.2) F (𝓝 0)) :
    ∀ᶠ i in F, Ncomp f g (X i) < 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := parts_c (smooth_N β f g) (smooth_N 0 f g)
  have hl := ((hb.mul (h₁.tendsto.comp ht)).add (h₂.tendsto.comp ht)).add
    (hd.mul (h₃.tendsto.comp ht))
  rw [bPart_N,mul_zero,zero_add,zero_mul,add_zero] at hl
  have hv : Tendsto (fun i => Ncomp f g (X i)/(X i).1.1.2) F
      (𝓝 (aPart (Ncomp f g) (ref 0 k β T))) := by
    apply hl.congr'
    filter_upwards [ht.eventually (axis_vanish hM f g β),ha,hm] with i hi hα hx
    rw [split _ _ (hi hx).2]
    simp only [Function.comp_apply]
    field_simp
  filter_upwards [hv.eventually (gt_mem_nhds (aPart_neg β f g)),ha] with i hi hα
  exact (div_neg_iff.mp hi).resolve_left (fun h => h.2.not_ge hα.le) |>.1

theorem cut_slope (hM : Fits M a k) (f : Side w c v a k T) (g : Side w c v (-a) k T)
    (ht : Tendsto X F (𝓝 (ref a k β T))) (hm : ∀ᶠ i in F, cone (X i))
    (ha₀ : 0 ≤ a) (ha : ∀ᶠ i in F, 0 < (X i).1.1.2)
    (hb : Tendsto (fun i => (X i).1.2/(X i).1.1.2) F (𝓝 B))
    (hd : Tendsto (fun i => (X i).2/(X i).1.1.2) F (𝓝 0)) :
    ∀ᶠ i in F, Ncomp f g (X i) < 0 := by
  rcases ha₀.eq_or_lt with h|h
  · subst a
    exact sym_slope hM f g ht hm ha hb hd
  have hn : Ncomp f g (ref a k β T) < 0 := by
    rw [ref_N]
    exact mul_neg_of_pos_of_neg (f.entrance.reg.factorN_pos a)
      (mul_neg_of_neg_of_pos (neg_neg_of_pos h) (f.entrance.reg.slopeS_pos a))
  exact ht.eventually ((smooth_N β f g).continuousAt.eventually (gt_mem_nhds hn))

end Far
end CrossZero.UpperArc
