module

public import CrossZero.CuspRank

@[expose] public section

/-! Inverting the three equations while preserving the prescribed slice. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp

open Mixed
variable {x y : Space} {p : Params} {Q : ℝ}

def Nondegenerate (x y : Space) : Prop :=
  Rank x y ∧ deriv (deriv ((unpack (x,y)).1.D 1)) y.2.2 ≠ 0

def LocalBranch (x y : Space) : Prop :=
  ∃ ψ : Space → Space, AnalyticAt ℝ ψ x ∧ ψ x = y ∧
    (∀ᶠ u in 𝓝 x, Solves u (ψ u)) ∧
    ∀ᶠ z : Space × Space in 𝓝 (x,y), Solves z.1 z.2 → ψ z.1 = z.2

theorem Nondegenerate.inverse (r : Nondegenerate x y) (h : Solves x y) :
    ∃ g : Space × Space → Space, ContDiffAt ℝ ω g (x,0) ∧ g (x,0) = y ∧
     (∀ᶠ z : Space × Space in 𝓝 (x,0),
       (unpack (z.1,g z)).1.openTurn (g z).2.2 ∧ jet (unpack (z.1,g z)) = z.2) ∧
     ∀ᶠ z : Space × Space in 𝓝 (x,y), Solves z.1 z.2 → g (z.1,0) = z.2 := by
  have hs := system_analytic (v := (x,y)) h.1
  obtain ⟨G,hg,he,hl,hr⟩ := Radius.inverse (solves_iff.mp h).2 hs (r.1.nonsingular h r.2)
  have ht : Tendsto (unpack ∘ G) (𝓝 (x,0)) (𝓝 (unpack (x,y))) := by
    rw [← he]
    exact (unpack_continuous.continuousAt.comp hg.continuousAt).tendsto
  have ho : (unpack (x,y)).1.openTurn (unpack (x,y)).2 := h.1
  refine ⟨fun z => (G z).2,hg.snd,congrArg Prod.snd he,?_,?_⟩
  · filter_upwards [hr,ht.eventually ho.eventually_joint] with z hz hv
    have h₁ : (G z).1 = z.1 := (congrArg Prod.fst (show system (G z) = z from hz) : (system (G z)).1 = z.1)
    have h₂ : jet (unpack (G z)) = z.2 := congrArg Prod.snd hz
    rw [← h₁]
    exact ⟨hv,h₂⟩
  filter_upwards [hl] with z hz hv
  rw [← (solves_iff.mp hv).2]
  exact congrArg Prod.snd hz

theorem Nondegenerate.branch (r : Nondegenerate x y) (h : Solves x y) :
    LocalBranch x y := by
  obtain ⟨g,ha,he,hr,hl⟩ := r.inverse h
  have hi : ContDiffAt ℝ ω (fun u : Space => (u,(0:Space))) x := by fun_prop
  refine ⟨fun u => g (u,0),(ha.comp (f := fun u => (u,0)) x hi).analyticAt,he,?_,hl⟩
  filter_upwards [hi.continuousAt.eventually hr] with u hu
  exact triple_iff.mpr hu

theorem multiplicity (h : Triple p Q) (hq : 1/2 < Q) (hn : deriv (deriv (p.D 1)) Q ≠ 0) :
    IsLimitCycle p.field (p.rootOrbit Q) ∧
    limitCycleMultiplicity p.field (p.rootOrbit Q) = 3 ∧ Qmax (p.rootOrbit Q) = Q := by
  obtain ⟨hΓ,he⟩ := h.root.orbit hq.le
  have hm : limitCycleMultiplicity p.field (p.rootOrbit Q) = 3 := by
    rw [(h.1.order hq h.2.1 hΓ he).1,h.1.order_succ one_ne_zero h.2.1,
      zeroOrder_deriv h.2.2.1,Transition.order_simple h.2.2.2 hn]
    norm_num
  exact ⟨hΓ.limit_of_finite_order (by rw [hm]; exact ENat.natCast_lt_top 3),hm,he⟩

end CrossZero.Cusp
