module

public import CrossZero.TimeStep

@[expose] public section

/-! Along a time step the vertical distance from the graph expands.
Hence every bounded orbit of that step lies on the graph. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber

lemma vanish {ι : Type} {ρ M : ℝ} {D : ι → ℝ} {g : ι → ι}
    (hρ : 0 ≤ ρ) (h1 : ρ < 1) (hM : ∀ x, D x ≤ M)
    (h : ∀ x, D x ≤ ρ * D (g x)) (x : ι) : D x ≤ 0 := by
  have hb (j : ℕ) (y : ι) : D y ≤ ρ^j * M := by
    induction j generalizing y with
    | zero => simpa using hM y
    | succ j hj =>
      rw [pow_succ',mul_assoc]
      exact (h y).trans (mul_le_mul_of_nonneg_left (hj _) hρ)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ h1).mul_const M
  rw [zero_mul] at ht
  exact ge_of_tendsto ht (Eventually.of_forall fun j => hb j x)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {T ε : ℝ} {Y : E × F → E × F} {u : E → F}

def departure (u : E → F) (z : E × F) := ‖z.2-u z.1‖

abbrev TimeStep (Y : E × F → E × F) (T : ℝ) (n : ℕ) :=
  Step (baseMap Y T) (remMap Y T) (Real.exp (-T)) (Real.exp (-T)) n

abbrev Fixed (Y : E × F → E × F) (T : ℝ) (u : E → F) :=
  ∀ x, u x = graphOp (baseMap Y T) (remMap Y T) (Real.exp (-T)) u x

namespace TimeStep
variable (s : TimeStep Y T n)
include s

lemma bound (he : Fixed Y T u) (hb : ∃ M ≥ 0, ∀ x, ‖u x‖ ≤ M)
    (hε : 0 ≤ ε) (hv : ∀ z, ‖remMap Y T z‖ ≤ ε) (x) : ‖u x‖ ≤ 2*ε := by
  obtain ⟨M,_,hM⟩ := hb
  have hp (y) : ‖u y‖ - 2*ε ≤ Real.exp (-T) * (‖u (along (baseMap Y T) u y)‖ - 2*ε) := by
    have hx := he y
    rw [graphOp] at hx
    have hh := norm_add_le (remMap Y T (y,u y)) (Real.exp (-T) • u (along (baseMap Y T) u y))
    rw [← hx,norm_smul,Real.norm_of_nonneg s.scale] at hh
    nlinarith [hv (y,u y),mul_le_mul_of_nonneg_right
      (show Real.exp (-T) ≤ 1/2 by linarith [s.small]) hε]
  exact sub_nonpos.mp (vanish (D := fun x => ‖u x‖-2*ε) (g := along (baseMap Y T) u)
    s.scale (by linarith [s.small]) (M := M-2*ε) (fun y => sub_le_sub (hM y) le_rfl) hp x)

lemma departure_step (he : Fixed Y T u) (hl : Lip 1 u) (z : E × F) :
    departure u z ≤ (2*Real.exp (-T)) * departure u (track Y (T+1) z T) := by
  let w := (z.1,u z.1)
  let e := track Y (T+1) z T
  let c := Real.exp (-T)
  have hw : ‖z-w‖ = departure u z := by simp [w,departure,Prod.norm_def]
  have hd : z.2-u z.1 = remMap Y T z-remMap Y T w + c • (e.2-u (baseMap Y T w)) := by
    have hh : u z.1 = remMap Y T w + c • u (baseMap Y T w) := he z.1
    have hh' : remMap Y T z = z.2-c • e.2 := rfl
    rw [hh',hh,smul_sub]
    abel
  have h₁ : ‖e.2-u (baseMap Y T w)‖ ≤ departure u e + 2*departure u z := by
    refine (norm_sub_le_norm_sub_add_norm_sub e.2 (u e.1) _).trans (add_le_add le_rfl
      ((hl _ _).trans ?_))
    rw [one_mul,← hw]
    exact s.lip_base z w
  have h₂ := norm_add_le (remMap Y T z-remMap Y T w) (c • (e.2-u (baseMap Y T w)))
  rw [← hd,norm_smul,Real.norm_of_nonneg s.scale] at h₂
  have hh : departure u z ≤ c*departure u z + c*(departure u e+2*departure u z) := by
    refine h₂.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left h₁ s.scale))
    rw [← hw]
    exact s.lip_G _ _
  have hc : 6*c < 1 := s.small
  have h0 : 0 ≤ departure u z := norm_nonneg _
  change departure u z ≤ (2*c)*departure u e
  nlinarith [mul_le_mul_of_nonneg_right hc.le h0]

lemma on_graph {g : E → E} {Z : E → E × F} {M : ℝ}
    (he : Fixed Y T u) (hl : Lip 1 u) (hz : ∀ x, departure u (Z x) ≤ M)
    (hc : ∀ x, track Y (T+1) (Z x) T = Z (g x)) (x) :
    (Z x).2 = u (Z x).1 := by
  have h (x) := s.departure_step he hl (Z x)
  simp only [hc] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (vanish (D := fun x => departure u (Z x))
    (g := g) (mul_nonneg (by norm_num) s.scale) (by linarith [s.small]) hz h x))

omit s in
lemma forward (he : Fixed Y T u) (x) :
    track Y (T+1) (x,u x) T = (along (baseMap Y T) u x,u (along (baseMap Y T) u x)) := by
  refine Prod.ext rfl ?_
  have hh := he x
  rw [graphOp,remMap] at hh
  have hq : u x = u x - Real.exp (-T) • ((track Y (T + 1) (x,u x) T).2 -
      u (along (baseMap Y T) u x)) := by
    refine hh.trans ?_
    rw [smul_sub]
    dsimp
    abel
  have hh' := sub_eq_self.mp hq.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh').resolve_left (Real.exp_pos _).ne')

end TimeStep
end CrossZero.Fiber
