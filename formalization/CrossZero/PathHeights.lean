module

public import CrossZero.PathCounts

@[expose] public section

/-! The actual height, including the cap. The whole intervening
interval is represented and the distance variable is single-valued. -/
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

def family (P : Setup) (r δ g : ℝ) := params (P.c*r) g δ
def endpoint (P : Setup) (r δ g : ℝ) := P.l.e.E (coord (atPath r 0 g δ)).1
def height (P : Setup) (r δ g t : ℝ) := P.top (atPath r t g δ)
def heightPair (P : Setup) (r δ : ℝ) (x : ℝ × ℝ) := P.height r δ x.1 x.2

lemma height_eq (P : Setup) (r δ g t : ℝ) :
    P.height r δ g t = (P.endpoint r δ g-t^P.J)/(P.c*r)^2 := by
  rw [height,top_eq];rfl

lemma height_zero (P : Setup) (r δ g : ℝ) :
    P.height r δ g 0 = P.endpoint r δ g/(P.c*r)^2 := by
  rw [height_eq,zero_pow P.power.ne',_root_.sub_zero]

lemma height_cont (P : Setup) (r δ g : ℝ) : Continuous (P.height r δ g) := by
  simp_rw [funext (P.height_eq r δ g)];fun_prop

lemma family_c (P : Setup) (r δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (P.family r δ) := by
  unfold family params;fun_prop

lemma height_c (P : Setup)
    (he : ContDiffAt ℝ 16 P.l.e.E (coord (atPath r 0 g δ)).1) (t : ℝ) :
    ContDiffAt ℝ 16 (P.heightPair r δ) (g,t) := by
  have hh : ContDiffAt ℝ 16 (fun x : ℝ × ℝ => P.endpoint r δ x.1) (g,t) :=
    he.comp _ (f := fun x : ℝ × ℝ => (coord (atPath r 0 x.1 δ)).1)
      (by unfold atPath;fun_prop)
  have hf : P.heightPair r δ = fun x : ℝ × ℝ =>
      (P.endpoint r δ x.1-x.2^P.J)/(P.c*r)^2 := funext fun x => P.height_eq _ _ _ _
  rw [hf]
  exact (hh.sub (contDiffAt_snd.pow _)).div_const _

lemma height_anti (P : Setup) (hr : 0 < r) (ht : 0 ≤ t) (htu : t < u) (g δ : ℝ) :
    P.height r δ g u < P.height r δ g t := by
  rw [height_eq,height_eq]
  exact div_lt_div_of_pos_right (sub_lt_sub_left (pow_lt_pow_left₀ htu ht P.power.ne') _)
    (sq_pos_of_pos (mul_pos P.pos hr))

lemma height_between (P : Setup) (hs : 0 < s)
    (hy : y ∈ Ioo (P.height r δ g s) (P.height r δ g 0)) :
    ∃ t ∈ Ioo (0:ℝ) s, P.height r δ g t = y :=
  intermediate_value_Ioo' hs.le (P.height_cont r δ g).continuousOn hy

lemma height_motion (P : Setup) (hr : 0 < r) (ht : 0 < t) (g δ : ℝ) :
    ∃ v < 0, HasDerivAt (P.height r δ g) v t := by
  have h := (((hasDerivAt_id' t).pow P.J).const_sub (P.endpoint r δ g)).div_const ((P.c*r)^2)
  have hj : 0 < (P.J:ℝ) := by exact_mod_cast P.power
  rw [funext (P.height_eq r δ g)]
  exact ⟨_,div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
    (sq_pos_of_pos (mul_pos P.pos hr)),h⟩

end Setup
end CrossZero.Transition
