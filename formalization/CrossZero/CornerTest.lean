module

public import CrossZero.CornerPattern

@[expose] public section

/-! Classification on one physical interval. Neither the sign of
the endpoint defect nor that of the signed phase is fixed in advance. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
variable {D q F T : ℝ → ℝ} {β l r t u s V W : ℝ}

def Tracks (D q F : ℝ → ℝ) (t : ℝ) :=
  ∃ k : ℝ → ℝ, 0 < k t ∧ DifferentiableAt ℝ k t ∧
    ∀ᶠ u in 𝓝 t, deriv D (q u) = k u*F u

namespace Tracks
variable (h : Tracks D q F t)
include h

lemma unit (hs : DifferentiableAt ℝ (deriv D) (q t))
    (hq : DifferentiableAt ℝ q t) (hf : DifferentiableAt ℝ F t) :
    UnitSlope D q F t := by
  obtain ⟨k,hk,hc,he⟩ := h
  refine ⟨_,hk,he.self_of_nhds,fun hz => ?_⟩
  have hh : HasDerivAt (fun u => deriv D (q u)) (deriv k t*F t + k t*deriv F t) t :=
    (hc.hasDerivAt.mul hf.hasDerivAt).congr_of_eventuallyEq he
  simpa only [hz,mul_zero,zero_add] using (hs.hasDerivAt.comp t hq.hasDerivAt).unique hh

lemma transfer {G : ℝ → ℝ} (hG : DifferentiableAt ℝ G t) (hp : 0 < G t)
    (he : ∀ᶠ u in 𝓝 t, F u = G u*T u) : Tracks D q T t := by
  obtain ⟨k,hk,hc,hk'⟩ := h
  refine ⟨fun u => k u*G u,mul_pos hk hp,hc.mul hG,?_⟩
  filter_upwards [he,hk'] with u hu hu'
  rw [hu',hu,mul_assoc]

end Tracks

structure Test (D q F T : ℝ → ℝ) (ρ β t : ℝ) : Prop where
  unit : UnitSlope D q F t
  rise : 0 < deriv T t
  rate : ∃ k > 0, HasDerivAt F (k*ρ*T t) t
  pos : β ≤ 0 → 0 < T t
  left : 0 ≤ β → ρ ≤ 0 → 0 < F t
  right : β ≤ 0 → 0 ≤ ρ → F t < 0

theorem Span.classify {ρ : ℝ} (h : Span D q β l t r)
    (hs : ∀ x ∈ Icc l r, Test D q F T ρ β x) :
    CriticalLast D β (q l) (q t) := by
  have hu := fun x hx => (hs x hx).unit
  rcases lt_or_ge 0 β with hb|hb
  · rcases lt_or_ge 0 ρ with hp|hp
    · apply h.reversal (T := T) hb hu
      intro x hx
      obtain ⟨k,hk,hk'⟩ := (hs x hx).rate
      exact ⟨(hs x hx).rise,k*ρ,mul_pos hk hp,hk'⟩
    exact h.directed_pos fun x hx => (hu x hx).pos ((hs x hx).left hb.le hp)
  rcases lt_or_ge ρ 0 with hp|hp
  · rcases hb.eq_or_lt with he|he
    · exact h.directed_pos fun x hx => (hu x hx).pos ((hs x hx).left he.ge hp.le)
    apply h.down he hu
    intro x hx
    obtain ⟨k,hk,hd⟩ := (hs x hx).rate
    exact hd.deriv.trans_lt (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk hp)
      ((hs x hx).pos hb))
  exact h.directed_neg fun x hx => (hu x hx).neg ((hs x hx).right hb hp)

end CrossZero.UpperArc.Corner
