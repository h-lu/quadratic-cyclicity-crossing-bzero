module

public import CrossZero.LargeCoefficients

@[expose] public section

/-! The a coefficient in the numerator at the fully symmetric
base is strictly negative. The proof uses the nearby face formula,
with the same chosen entrance maps throughout. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Far
open Horizontal
variable {N : ℕ} {v c a k T M β : ℝ}
  {b : Chart (outer M) (2+1)} {w : Weight b (N+1)}

lemma varying_N (f : Side w c v 0 k T) (g : Side w c v (-(0:ℝ)) k T) :
    ∀ᶠ a in 𝓝 (0:ℝ), Ncomp f g (ref a k 0 T) = factorN a k T * (-a*slopeS a k T) := by
  have ht : ContinuousAt (fun t => (preset t k 0,T)) 0 := by unfold preset;fun_prop
  filter_upwards [ht.eventually (zero_face (p := preset 0 k 0) f g)] with t hx
  exact (hx rfl).2.trans (Regular.leadingN_zero (p := preset t k 0) f.entrance.reg rfl rfl)

lemma aPart_N (β : ℝ) (f : Side w c v 0 k T) (g : Side w c v (-(0:ℝ)) k T) :
    aPart (Ncomp f g) (ref 0 k β T) = -factorN 0 k T * slopeS 0 k T := by
  rw [aPart_independent]
  have h := smooth_N 0 f g
  have hc := (parts_c h h).2.1
  have ht : ContinuousAt (fun t => ref t k 0 T) 0 := by unfold ref;fun_prop
  have hj := hc.comp (f := fun t => ref t k 0 T) ht
  have hs : ContinuousAt (fun t : ℝ => ((t,k),T)) 0 := by fun_prop
  have h₁ := (f.entrance.reg.factorN_c 0).comp (f := fun t : ℝ => ((t,k),T)) hs
  have h₂ := (f.entrance.reg.slopeS_c 0).comp (f := fun t : ℝ => ((t,k),T)) hs
  have hr : Tendsto (fun t => -factorN t k T*slopeS t k T) (𝓝[>] 0)
      (𝓝 (-factorN 0 k T*slopeS 0 k T)) :=
    (h₁.neg.mul h₂).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (hj.tendsto.mono_left nhdsWithin_le_nhds) hr ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (varying_N f g)] with t hp he
  apply mul_left_cancel₀ (ne_of_gt hp)
  rw [Function.comp_apply,aPart_eq,he,zero_N]
  ring

lemma aPart_neg (β : ℝ) (f : Side w c v 0 k T) (g : Side w c v (-(0:ℝ)) k T) :
    aPart (Ncomp f g) (ref 0 k β T) < 0 := by
  rw [aPart_N]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (f.entrance.reg.factorN_pos 0))
    (f.entrance.reg.slopeS_pos 0)

lemma determinant (hb : |β| < 2) (f : Side w c v 0 k T) (g : Side w c v (-(0:ℝ)) k T) :
    let x := ref 0 k β T
    0 < bPart (Dcomp f g) x*aPart (Ncomp f g) x - aPart (Dcomp f g) x*bPart (Ncomp f g) x := by
  dsimp only
  rw [bPart_N,mul_zero,_root_.sub_zero]
  exact mul_pos_of_neg_of_neg (bPart_neg hb f g) (aPart_neg β f g)

end CrossZero.UpperArc.Far
