module

public import CrossZero.UpperFoot

@[expose] public section

/-! The foot is jointly smooth. Its derivative in the energy
parameter satisfies the exact cubic differential equation. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {a k s t e T : ℝ}

lemma Clear.near (h : Clear a k s) (hs : 0 < s) :
    ∀ᶠ x in 𝓝 ((a,k),s), Clear x.1.1 x.1.2 x.2 := by
  have h₀ : ∀ᶠ x in 𝓝 ((a,k),s), ∀ t ∈ Icc (0:ℝ) 1, 0 < D x.1.1 x.1.2 (x.2*t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc : Continuous (fun z : (Plane × ℝ) × ℝ => D z.1.1.1 z.1.1.2 (z.1.2*z.2)) := by
      unfold D;fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (h.2 _
      ⟨mul_nonneg hs.le ht.1,mul_le_of_le_one_right hs.le ht.2⟩))
  filter_upwards [h₀,continuousAt_snd.eventually (lt_mem_nhds hs)] with x hx hp
  refine ⟨hp.le,fun t ht => ?_⟩
  have hh := hx (t/x.2) ⟨div_nonneg ht.1 hp.le,(div_le_one hp).mpr ht.2⟩
  rwa [mul_div_cancel₀ _ hp.ne'] at hh

lemma Regular.near (h : Regular k T) : ∀ᶠ x : Plane in 𝓝 (k,T), Regular x.1 x.2 := by
  have hc : Continuous (fun z : Plane => base z.1 z.2) := by unfold base;fun_prop
  exact (continuousAt_snd.eventually (lt_mem_nhds h.1)).and
    (hc.continuousAt.eventually (lt_mem_nhds h.2))

lemma root_c (a k : ℝ) (he : 0 < e) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) (fun x : Plane × ℝ => root x.1.1 x.1.2 x.2) ((a,k),e) := by
  let p := ((a,k),e)
  let s := root a k e
  obtain ⟨hc,hi⟩ := root_spec a k he
  have hp := root_pos a k he
  let F (x : (Plane × ℝ) × ℝ) := I x.1.1.1 x.1.1.2 x.2-x.1.2
  have hf : ContDiffAt ℝ (n+1:ℕ) F (p,s) :=
    (((hc.I_c (n+1)).comp (p,s) (f := fun x => (x.1.1,x.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd))).sub contDiffAt_fst.snd
  have hd : HasDerivAt (fun u => F (p,u)) (time a k s) s := hc.I_deriv.sub_const e
  obtain ⟨g,hg,hg',hg'',_⟩ := implicit_finite (Nat.succ_pos _) hf (sub_eq_zero.mpr hi) hd
    (div_pos hp hc.pos).ne'
  apply hg'.congr_of_eventuallyEq
  have ht : Tendsto (fun x => (x.1,g x)) (𝓝 p) (𝓝 ((a,k),s)) := by
    rw [← hg]
    exact continuousAt_fst.prodMk hg'.continuousAt
  filter_upwards [hg'',ht.eventually (hc.near hp),continuousAt_snd.eventually (lt_mem_nhds he)]
    with x hx h₁ h₂
  have hh := root_spec x.1.1 x.1.2 h₂
  exact I_injective hh.1 h₁ (hh.2.trans (sub_eq_zero.mp hx).symm)

lemma root_deriv (a k : ℝ) (he : 0 < e) :
    HasDerivAt (root a k) (D a k (root a k e)/root a k e) e := by
  have hd := lastD_eq (root_c a k he 0)
  obtain ⟨hc,hi⟩ := root_spec a k he
  have hp := root_pos a k he
  have hh : I a k ∘ root a k =ᶠ[𝓝 e] (fun t => t) := by
    filter_upwards [lt_mem_nhds he] with t ht
    exact (root_spec _ _ ht).2
  have hv := (hc.I_deriv.comp e hd).unique
    ((hasDerivAt_id' e).congr_of_eventuallyEq hh)
  unfold time at hv
  exact hd.congr_deriv (by
    rw [eq_div_iff hp.ne']
    have h := hc.pos.ne'
    field_simp at hv
    linarith)

def atEnergy (a k e : ℝ) := 1/root a k e
def cubic (a k y : ℝ) := y^2+a*y+k

lemma energy_ode (a k : ℝ) (he : 0 < e) :
    HasDerivAt (atEnergy a k) (-(atEnergy a k e)*cubic a k (atEnergy a k e)) e := by
  have hp := root_pos a k he
  refine ((hasDerivAt_const _ (1:ℝ)).div (root_deriv a k he) hp.ne').congr_deriv ?_
  unfold atEnergy D cubic
  field_simp
  ring

lemma energy_pos (a k : ℝ) (he : 0 < e) : 0 < atEnergy a k e := one_div_pos.mpr (root_pos a k he)

lemma cubic_pos (a k : ℝ) (he : 0 < e) : 0 < cubic a k (atEnergy a k e) := by
  have hp := root_pos a k he
  have hh := (root_spec a k he).1.pos
  unfold cubic atEnergy
  field_simp
  unfold D at hh
  linarith

lemma Regular.foot_c (h : Regular k T) (a : ℝ) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) (fun x : Plane × ℝ => foot x.1.1 x.1.2 x.2) ((a,k),T) := by
  have hE := (h.E_c (n+1)).comp ((a,k),T) (f := fun x => (x.1.2,x.2))
    (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  have hi := (root_c a k h.E_pos n).comp ((a,k),T) (f := fun x => (x.1,E x.1.2 x.2))
    (contDiffAt_fst.prodMk hE)
  exact contDiffAt_const.div hi (root_pos _ _ h.E_pos).ne'

lemma Regular.foot_deriv (h : Regular k T) (a : ℝ) :
    HasDerivAt (foot a k) ((-foot a k T*cubic a k (foot a k T))*(1/base k T)) T :=
  (energy_ode a k h.E_pos).comp T h.E_deriv

end CrossZero.UpperArc
