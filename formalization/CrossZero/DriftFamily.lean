module

public import CrossZero.SimpleCrossing
public import CrossZero.MelnikovSlope

@[expose] public section

/-! A single scalar coefficient b resolves simultaneous sign changes
of the splitting integral. B, k, α and δ are kept fixed in this step. -/
noncomputable section
open Set Filter Topology
namespace CrossZero

namespace Params
open ImplicitRoots
def withB (p : Params) (y : ℝ) : Params := (p.B,p.k,p.α,y,p.δ)
@[simp] lemma withB_self (p : Params) : p.withB p.b = p := rfl
@[fun_prop] lemma withB_cont (p : Params) : Continuous p.withB := by unfold withB; fun_prop

def family (p : Params) (v : ℝ × ℝ) : ℝ := (p.withB v.2).f v.1

def bSlope (p : Params) (x : ℝ) : ℝ :=
  fderiv ℝ (fun v : Params × ℝ => v.1.f v.2) (p,x) (((0,0,0,1,0):Params),0)

variable {p : Params} {x y l r : ℝ}

lemma openTurn.family_smooth (h : (p.withB y).openTurn x) :
    Smooth p.family (x,y) := by
  let g : ℝ × ℝ → Params × ℝ := fun v => (p.withB v.2,v.1)
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) g (x,y) := by unfold g withB; fun_prop
  exact h.f_joint_smooth.comp (f := g) (x,y) hg

lemma openTurn.bSlope_eq (h : (p.withB y).openTurn x) :
    (p.withB y).bSlope x = dy p.family (x,y) := by
  have hd : HasDerivAt (fun t => (p.withB t,x)) (((0,0,0,1,0):Params),0) y :=
    ((hasDerivAt_const y p.B).prodMk ((hasDerivAt_const y p.k).prodMk
      ((hasDerivAt_const y p.α).prodMk ((hasDerivAt_id' y).prodMk
        (hasDerivAt_const y p.δ))))).prodMk (hasDerivAt_const y x)
  have hs := (h.f_joint_smooth.differentiableAt (by simp)).hasFDerivAt
  have he := hs.comp_hasDerivAt (f := fun t => (p.withB t,x)) y hd
  exact he.unique (openTurn.family_smooth h).yderiv

lemma openTurn.bSlope_cont (h : p.openTurn x) :
    ContinuousAt (fun v : Params × ℝ => v.1.bSlope v.2) (p,x) :=
  (h.f_joint_smooth.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

def RegularB (p : Params) (l r : ℝ) : Prop :=
  ∀ x ∈ Icc l r, p.openTurn x ∧ p.bSlope x ≠ 0

theorem RegularB.eventually (h : p.RegularB l r) : ∀ᶠ v in 𝓝 p, v.RegularB l r := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  have he := h _ hx
  exact he.1.eventually_joint.and (he.1.bSlope_cont.eventually_ne he.2)

theorem RegularB.good (h : p.RegularB l r) : Good p.family l r p.b := by
  intro x hx
  have he := h _ hx
  have ht : Tendsto (fun v : ℝ × ℝ => (p.withB v.2,v.1)) (𝓝 (x,p.b)) (𝓝 (p,x)) :=
    ((withB_cont p).continuousAt.tendsto.comp continuousAt_snd).prodMk_nhds continuousAt_fst
  filter_upwards [ht.eventually he.1.eventually_joint,
    ht.eventually (he.1.bSlope_cont.eventually_ne he.2)] with v hv hd
  exact ⟨openTurn.family_smooth hv,(openTurn.bSlope_eq hv).symm.trans_ne hd⟩

lemma simple_spec (h : Simple p.family l r y) (hr : (p.withB y).RegularB l r) :
    ∃ x ∈ Ioo l r, (p.withB y).root x ∧ (p.withB y).D 1 x ≠ 0 := by
  obtain ⟨x,hx,he,hd⟩ := h
  have ho := (hr x (Ioo_subset_Icc_self hx)).1
  refine ⟨x,hx,⟨ho.1,ho.passes,he⟩,fun hz => hd ?_⟩
  exact (openTurn.family_smooth (p := p) (y := y) ho).xderiv.deriv.symm.trans
    ((ho.critical_iff one_ne_zero).mpr hz)

end Params

namespace Melnikov
open ImplicitRoots

lemma ref_regularB {S l r : ℝ} (hl : 64 ≤ l) (hr : r < S) : (ref S).RegularB l r := by
  intro t ht
  have hu := ref_open (hl.trans ht.1) (ht.2.trans_lt hr)
  have he := Params.openTurn.bSlope_eq (p := ref S) (y := 0) hu
  have hd := (Params.openTurn.family_smooth (p := ref S) (y := 0) hu).yderiv
  exact ⟨hu,he.trans_ne (hd.deriv.symm.trans_ne
    (b_transverse (hl.trans ht.1) (ht.2.trans_lt hr)).ne)⟩

end Melnikov
end CrossZero
