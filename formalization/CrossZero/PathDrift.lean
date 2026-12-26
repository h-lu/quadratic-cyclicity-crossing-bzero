module

public import CrossZero.PathChart

@[expose] public section

/-! Smooth extension of the true displacement to the upper endpoint.
The drift separates with a positive coefficient at the origin. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}
namespace Setup
variable (P : Setup)

lemma shift_smooth :
    ContDiffAt ℝ 7 (fun x => Center.shift P.b P.c (coord x)) 0 ∧
      0 < Center.shift P.b P.c (coord 0) := by
  obtain ⟨hc,hp⟩ := Peak.shift_c P.l P.j
  rw [← coord_zero] at hc hp
  exact ⟨(hc.of_le (by norm_num : (7:ℕ∞ω) ≤ ↑(8+1:ℕ))).comp _ (f := coord)
    coord_c.contDiffAt,hp⟩

lemma D_factor : ∃ R : Full → ℝ, ContDiffAt ℝ 7 R 0 ∧
    ∀ x, P.Δ x = x.1.1.1^4*R x := by
  obtain ⟨R,hR,he⟩ := Peak.power P.l P.j
  rw [← coord_zero] at hR
  exact ⟨fun x => R (coord x),hR.comp _ coord_c.contDiffAt,fun x => by
    rw [Δ,he,coord_m]⟩

lemma F_smooth : ContDiffAt ℝ 7 P.F 0 := by
  obtain ⟨R,hR,he⟩ := P.D_factor
  have hΔ : ContDiffAt ℝ 7 P.Δ 0 := by
    rw [funext he];fun_prop
  exact (contDiffAt_snd.mul P.shift_smooth.1).add hΔ

lemma F_drift : 0 < lastD P.F 0 := by
  obtain ⟨R,hR,he⟩ := P.D_factor
  have hv (δ : ℝ) : P.F (0,δ) = δ * Center.shift P.b P.c (coord (0,δ)) := by
    simp [F,he]
  have hd := (hasDerivAt_id' (0:ℝ)).mul
    (lastD_eq (x := (0,(0:ℝ))) (n := 6) P.shift_smooth.1)
  change 0 < deriv (fun d => P.F (0,d)) 0
  simp only [hv]
  simp only [one_mul,zero_mul,add_zero] at hd
  exact hd.deriv.trans_gt P.shift_smooth.2

structure Coefficient (P : Setup) where
  U : Full → ℝ
  positive : 0 < U 0
  smooth : ContDiffAt ℝ 6 U 0
  identity : ∀ᶠ x in 𝓝 (0:Full), P.F x = P.TL x.1-P.TR x.1+x.2*U x

lemma coefficient : Nonempty P.Coefficient := by
  obtain ⟨U,hU,hs,he⟩ := factor_last (p := (0:Arg)) (n := 5) P.F_smooth
  refine ⟨⟨U,hU.trans_gt P.F_drift,hs,?_⟩⟩
  filter_upwards [he] with x hx
  rw [hx,F_zero]

lemma TR_smooth : ContDiffAt ℝ 8 P.TR 0 := by
  have hc := P.j.tail_c (by decide)
  rw [← swap_zero] at hc
  exact hc.comp _ (f := fun z : Arg => swap (coord (z,0))) (by fun_prop)

lemma TL_smooth : ContDiffAt ℝ 8 P.TL 0 := by
  have hc := P.l.tail_c (by decide)
  rw [← coord_zero] at hc
  exact hc.comp _ (f := fun z : Arg => coord (z,0)) (by fun_prop)

lemma TR_factor : ∃ R : Arg → ℝ, ContDiffAt ℝ 7 R 0 ∧ ∀ z, P.TR z = z.1.1^4*R z := by
  obtain ⟨R,hR,he⟩ := P.j.small (by decide)
  rw [← swap_zero] at hR
  exact ⟨fun z => R (swap (coord (z,0))),
    hR.comp _ (f := fun z : Arg => swap (coord (z,0))) (by fun_prop),
    fun z => by rw [TR,he,swap,Settings.flip_m,coord_m];rfl⟩

end Setup
end CrossZero.Transition
