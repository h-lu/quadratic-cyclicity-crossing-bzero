module

public import CrossZero.IncomingFlight

@[expose] public section

/-! Inversion of the regular flight to the top. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

lemma factor_last {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {p : P} {n : ℕ} {g : P × ℝ → ℝ} (h : ContDiffAt ℝ (n+2:ℕ) g (p,0)) :
    ∃ A : P × ℝ → ℝ, A (p,0) = lastD g (p,0) ∧ ContDiffAt ℝ (n+1:ℕ) A (p,0) ∧
      ∀ᶠ x in 𝓝 (p,(0:ℝ)), g x = g (x.1,0)+x.2*A x := by
  obtain ⟨A,hA,he⟩ := smooth_division (n := n+1) h
  refine ⟨A,?_,hA,he⟩
  have hd : HasDerivAt (fun t => g (p,t)) (A (p,0)) 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).mul (lastD_eq (n := n) hA)).const_add (g (p,0))
    apply (hh.congr_deriv (by simp)).congr_of_eventuallyEq
    exact (show ContinuousAt (fun t => (p,t)) (0:ℝ) by fun_prop).eventually he
  exact hd.deriv.symm

variable {d W : ℝ} {c : Form d}

def tip (d : ℝ) := (ref d,top d)

structure Gap (u : Up c W) where
  t : Params × ℝ → ℝ
  A : Params × ℝ → ℝ
  t0 : t (tip d) = 0
  tc : ContDiffAt ℝ 10 t (tip d)
  Ac : ContDiffAt ℝ 9 A (tip d)
  pos : 0 < A (tip d)
  spec : ∀ᶠ z in 𝓝 (tip d), u.Q (z.1,t z) = z.2 ∧ t z = (u.E z.1-z.2)*A z ∧ 0 < A z

theorem gap (u : Up c W) : Nonempty (Gap u) := by
  let F : (Params × ℝ) × ℝ → ℝ := fun x => u.Q (x.1.1,x.2)-x.1.2
  have hc : ContDiffAt ℝ 10 F (tip d,0) :=
    (ContDiffAt.comp (g := u.Q) (f := fun x : (Params × ℝ) × ℝ => (x.1.1,x.2))
      (tip d,0) u.qc (by fun_prop)).sub (by fun_prop)
  have he : F (tip d,0) = 0 := sub_eq_zero.mpr u.q0
  have hd : HasDerivAt (fun t => F (tip d,t)) (lastD u.Q (ref d,0)) 0 :=
    (partial_last (n := 10) (by decide) u.qc).sub_const (top d)
  obtain ⟨t,h0,ht,heq,_⟩ := implicit_finite (n := 10) (by decide) hc he hd u.transverse.ne
  obtain ⟨B,hB,hcB,hg⟩ := factor_last (n := 8) u.qc
  let k := fun z : Params × ℝ => (z.1,t z)
  have hk : ContDiffAt ℝ 10 k (tip d) := contDiffAt_fst.prodMk ht
  have ek : k (tip d) = (ref d,0) := Prod.ext rfl h0
  have hn := hB.trans_lt u.transverse
  rw [← ek] at hcB hg hn
  have hA : ContDiffAt ℝ 9 (fun z => -(B (k z))⁻¹) (tip d) :=
    ((hcB.comp _ (f := k) (hk.of_le (by norm_num))).inv hn.ne).neg
  refine ⟨⟨t,fun z => -(B (k z))⁻¹,h0,ht,hA,neg_pos.mpr (inv_lt_zero.mpr hn),?_⟩⟩
  filter_upwards [heq,hk.continuousAt.eventually hg,
    (hcB.continuousAt.comp (f := k) hk.continuousAt).eventually (gt_mem_nhds hn)]
    with z hf h1 hn'
  have hi : u.Q (z.1,t z) = z.2 := sub_eq_zero.mp hf
  change u.Q (z.1,t z) = u.E z.1 + t z * B (k z) at h1
  rw [hi] at h1
  refine ⟨hi,?_,neg_pos.mpr (inv_lt_zero.mpr hn')⟩
  rw [h1]
  have hnz : B (k z) ≠ 0 := hn'.ne
  field_simp
  ring

namespace Gap
variable {u : Up c W} (g : Gap u)
lemma tends : Tendsto (fun z => (z.1,g.t z)) (𝓝 (tip d)) (𝓝 (ref d,0)) := by
  rw [← g.t0]; exact continuousAt_fst.prodMk g.tc.continuousAt
lemma flies : ∀ᶠ z in 𝓝 (tip d), FromTop z.1 (c.enter W (z.1,g.t z)) z.2 := by
  filter_upwards [g.tends.eventually u.flight,g.spec] with z h h'
  rwa [h'.1] at h
end Gap

end CrossZero.Saddle
