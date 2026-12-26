module

public import CrossZero.EquatorValidity

@[expose] public section

/-! The projected left foot is s times a smooth positive unit in
all variables, with an exact identity on the limiting fast family. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Fiber
variable {p : Settings} {c s a u T : ℝ} {z : Plane} {x : Family}
variable {n : ℕ} {K : Set BasePoint} {b : Chart K n} {v M : ℝ}

def face (z : Plane) : Family := (ref z.1,z.2)
@[fun_prop] lemma face_c {r : ℕ∞ω} : ContDiff ℝ r face := by unfold face ref atLimit;fun_prop

def FaceLaw (a : ℝ) (U : Family → ℝ) :=
  ∀ᶠ z : Plane in 𝓝 (a,0), 0 < z.2 → z.2*U (face z) = foot z.1 1 (1/z.2)

structure Profile (b : Chart K n) (c v a : ℝ) where
  U : Family → ℝ
  smooth : ContDiffAt ℝ (n+1:ℕ) U (tip a)
  pos : 0 < U (tip a)
  law : FaceLaw a U
  flight : ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 →
    Above (x.1.actual c).field (upperTurn x.1.δ (top c x))
      (b.read c x.1 (x.1.m*(x.2*U x)) v)

lemma W_near (ha : -2 < a) (hu : 0 < u) :
    ∀ᶠ z : Plane × ℝ in 𝓝 ((a,u),0), 0 < W z.1.1 z.2 z.1.2 := by
  have hI : ContinuousAt (fun z : Plane × ℝ => I z.1.1 1 z.1.2) ((a,u),0) :=
    ((clear ha hu.le).I_c 1).continuousAt.comp (x := ((a,u),(0:ℝ)))
      (f := fun z : Plane × ℝ => ((z.1.1,(1:ℝ)),z.1.2)) (by fun_prop)
  have hW : ContinuousAt (fun z : Plane × ℝ => W z.1.1 z.2 z.1.2) ((a,u),0) := by
    unfold W
    fun_prop
  exact hW.eventually (lt_mem_nhds (by simp [Real.exp_pos]))

set_option maxHeartbeats 400000 in
lemma Cut.profile (h : Cut b c v a u) (hc : 0 < c) (ha : -2 < a)
    (hv : ∀ᶠ z : Plane in 𝓝 (a,u), ValidAfter b c z.1 z.2) :
    Nonempty (Profile b c v a) := by
  let F (y : Trial) := normal b c y-v
  have hF : ContDiffAt ℝ (n+1:ℕ) F (tip a,u) :=
    (normal_c hc ha h.pos h.valid).sub contDiffAt_const
  have h₀ : F (tip a,u) = 0 := sub_eq_zero.mpr ((normal_tip b c ha h.pos).trans h.level)
  obtain ⟨d,hd,hd'⟩ := normal_deriv ha h.pos h.slope
  obtain ⟨τ,hτ,ht,he,_⟩ := Saddle.implicit_finite (Nat.succ_pos _) hF h₀
    (hd'.sub_const v) hd.ne
  let e (x : Family) := (x,τ x)
  have hi : ContDiffAt ℝ (n+1:ℕ) e (tip a) := contDiffAt_id.prodMk ht
  have h₁ : e (tip a) = (tip a,u) := Prod.ext rfl hτ
  have hs := unit_c b hc ha h.pos
  have hp := unit_pos b c ha h.pos
  have hh := passage hc ha h.pos h.valid
  rw [← h₁] at hs hp hh
  refine ⟨⟨unit b c ∘ e,hs.comp _ hi,hp,?_,?_⟩⟩
  · have hft : Tendsto (τ ∘ face) (𝓝 (a,(0:ℝ))) (𝓝 u) := by
      rw [← hτ]
      exact ht.continuousAt.tendsto.comp ((face_c (r := 1)).continuous.tendsto _)
    have hi' : Tendsto (fun z : Plane => (z.1,τ (face z))) (𝓝 (a,0)) (𝓝 (a,u)) :=
      continuousAt_fst.tendsto.prodMk_nhds hft
    have hw := (hi'.prodMk_nhds continuousAt_snd.tendsto).eventually (W_near ha h.pos)
    filter_upwards [hi'.eventually hv,continuousAt_fst.eventually (lt_mem_nhds ha),
      hft.eventually (lt_mem_nhds h.pos),hw] with z hz ha' hu hw hs
    exact exact_face ha' hs hu hw hz
  · filter_upwards [hi.continuousAt.eventually hh,he] with x hx he' hm hs
    have hn : normal b c (e x) = v := sub_eq_zero.mp he'
    exact hn ▸ hx hm hs

theorem profiles (b : Chart (outer M) n) (hM : 1 ≤ M) (hp : ‖ref a‖ < M) (ha : -2 < a) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ v in 𝓝[>] (0:ℝ), Nonempty (Profile b c v a) := by
  filter_upwards [at_edge b hM hp,self_mem_nhdsWithin] with c hc hc'
  obtain ⟨L,hL,hl⟩ := after hc
  filter_upwards [cuts hc hL] with v hv
  obtain ⟨u,hu,h⟩ := hv
  exact h.profile hc' ha (hl _ hu)

end CrossZero.UpperArc.Equator
