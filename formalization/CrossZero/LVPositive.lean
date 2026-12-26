module

public import CrossZero.LVSign

@[expose] public section

/-! Combining the algebra with actual periodic images. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Params.LV

def core (p : Params) (z : Plane) (r : ℝ) :=
  (1+aux p*q z)^2 + p.b*z.1*(1+aux p*q z) + p.B*z.1^2 + r*adjust p (aux p) z

lemma core_cont (z : Plane) (r : ℝ) :
    ContinuousAt (fun x : Params × (Plane × ℝ) => core x.1 x.2.1 x.2.2) (0,z,r) := by
  have hv : ContinuousAt (fun x : Params × (Plane × ℝ) => aux x.1) (0,z,r) :=
    aux_cont.comp (f := Prod.fst) (x := ((0:Params),z,r)) continuousAt_fst
  unfold core adjust lin C D s b B
  fun_prop (disch := norm_num)

lemma central_pos :
    ∀ᶠ p : Params in 𝓝 0, ∀ z : Plane, |z.1| ≤ 1/2 → 0 < q z →
      q z ≤ 2 → |p.δ| ≤ 32*q z → 0 < cert p (aux p) z := by
  let K : Set (Plane × ℝ) := (Icc (-(1/2)) (1/2) ×ˢ Icc (-1) 1) ×ˢ Icc (-32) 32
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have he : ∀ᶠ p : Params in 𝓝 0, ∀ u ∈ K, 0 < core p u.1 u.2 := by
    apply hK.eventually_forall_of_forall_eventually
    rintro ⟨z,r⟩ _
    apply continuousAt_const.eventually_lt (core_cont z r)
    simp [core,adjust,aux_zero,s,b,B]
  filter_upwards [he] with p hp z hx hq hu hd
  have hr : |p.δ / q z| ≤ 32 := by
    rwa [abs_div,abs_of_pos hq,div_le_iff₀ hq]
  have hc := hp (z,p.δ/q z) ⟨⟨abs_le.mp hx,by unfold q at hq hu; constructor <;> linarith⟩,
    abs_le.mp hr⟩
  convert mul_pos hq hc using 1
  simp only [cert,lvFactor,core]
  field_simp

variable {p : Params} {v : ℝ} {Γ : Orbit}

lemma orbit_positive (ha : |p.centralEq.1| ≤ 1/2 ∧ q p.centralEq ∈ Icc (1/2) 2)
    (hΓ : IsPeriodicOrbit p.field Γ) (hs : Surrounds Γ p.centralEq) :
    (∀ z ∈ Γ, 0 < q z) ∧ ∃ z ∈ Γ, |z.1| ≤ 1/2 ∧ q z ≤ 2 := by
  obtain ⟨z,hz,hx,hq,w,hw,hq'⟩ := vertical_hits hs
  refine ⟨hΓ.q_pos_of_high ⟨w,hw,by linarith [ha.2.1]⟩,z,hz,?_,hq.le.trans ha.2.2⟩
  rw [hx]
  exact ha.1

lemma residual_positive (h : locus p v) (hf : flat p v) (hδ : p.δ ≠ 0)
    (ha : |p.centralEq.1| ≤ 1/2 ∧ q p.centralEq ∈ Icc (1/2) 2)
    (hΓ : IsPeriodicOrbit p.field Γ) (hs : Surrounds Γ p.centralEq) :
    ∀ z ∈ Γ, 0 < residual p v z := by
  obtain ⟨hp,hw⟩ := orbit_positive ha hΓ hs
  intro z hz
  rcases le_total (q z) 4 with hu|hu
  · exact low_pos h hf ⟨(hp _ hz).le,hu⟩
  exact high_pos h hf hu (cap_estimate hf hδ hu
    (height_le_max hΓ (mem_filling hz)) fun hn => cap h hf hn hΓ hp hw)

lemma witness :
    ∀ᶠ p : Params in 𝓝 0, 0 < cert p (aux p) p.centralEq ∧
      ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ → Surrounds Γ p.centralEq →
        ∃ z ∈ Γ, 0 < cert p (aux p) z := by
  filter_upwards [central_mark,central_strip,central_pos,eventually_small] with p ha hw hc hf
  refine ⟨hc _ ha.1 (by linarith [ha.2.1]) ha.2.2 (by linarith [ha.2.1,hf.2.2.2.2]),?_⟩
  intro Γ hΓ hs
  obtain ⟨hp,z,hz,hx,hq⟩ := orbit_positive ha hΓ hs
  exact ⟨z,hz,hc _ hx (hp _ hz) hq (hw Γ hΓ hp _ hz hx)⟩

end CrossZero.Params.LV
