module

public import CrossZero.PathDiagram

@[expose] public section

/-! Return to B as the original coefficient of x². No change
of the other four coefficients is made anywhere on the interval. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}
namespace Setup
variable {P : Setup} {A η e : ℝ}
variable {i j m : ℝ}
variable {M : ℝ}
variable {ρ w : ℝ}
namespace Tube
variable (b : P.Tube A η s e M ε r δ i j m ρ ξ)
include b

lemma positive_factor : 0 < (P.c*r)^2 := sq_pos_of_pos (mul_pos P.pos b.scale.1)

lemma restore (B : ℝ) :
    P.family r δ (rescale ((P.c*r)^2) B) = sweep (P.c*r) δ B := by
  unfold family params sweep line rescale
  rw [mul_div_cancel₀ _ b.positive_factor.ne']

theorem diagram :
    let w := (P.c*r)^2
    Diagram (sweep (P.c*r) δ) ρ ξ (w*e) (w*i) (w*j)
      (P.images r δ (P.low M s r δ) ∘ rescale w)
      (P.images r δ (P.mid s m r δ) ∘ rescale w)
      (P.images r δ (P.high m r δ) ∘ rescale w) (P.merger j m r δ) := by
  intro w
  have hw : 0 < w := b.positive_factor
  have he : P.family r δ ∘ rescale w = sweep (P.c*r) δ := funext b.restore
  have hl := b.low_track.reparam (rescale_c w) (T := Icc (-(w*e)) (w*e))
    (fun _ h => abs_le.mp (rescale_bound hw (abs_le.mpr h)))
  have hm := b.mid_track.reparam (rescale_c w) (T := Ico (-(w*e)) (w*j))
    (fun _ => rescale_mid hw)
  have hh := b.high_track.reparam (rescale_c w) (T := Ioo (w*i) (w*j))
    (fun _ => rescale_high hw)
  rw [he] at hl hm hh
  refine ⟨⟨by rw [← mul_neg];exact mul_lt_mul_of_pos_left b.birth.1 hw,
      mul_neg_of_pos_of_neg hw b.birth.2⟩,
    ⟨mul_pos hw b.last.1,mul_lt_mul_of_pos_left b.last.2 hw⟩,hl,hm,hh,
    fun _ h => b.first_order (rescale_mid hw h),fun _ h => b.outer_order (rescale_high hw h),
    ?_,⟨b.coalesce.1.comp (rescale_lt hw j),b.coalesce.2.comp (rescale_lt hw j)⟩,
    b.nondegenerate_fold,?_,?_⟩
  · rw [Function.comp_apply,rescale_eq hw]
    exact b.last_order
  · intro B hB Γ
    rw [← b.restore B,← rescale_list hw]
    have hg := rescale_bound hw hB
    exact ⟨fun h => b.exhaust hg Γ h.1 h.2,b.contained hg Γ⟩
  intro B hB Γ
  rw [← b.restore B]
  exact b.near (rescale_bound hw hB) Γ

end Tube
end Setup
end CrossZero.Transition
