module

public import CrossZero.CuspSelection

@[expose] public section

attribute [local instance 2000] CrossZero.UniformUpper._proof_1

/-! Real images, multiplicity and Hausdorff approximation in the
original compactification. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Mixed UpperArc Realization Metric
variable {x y : Space} {ε M r : ℝ}

variable {p : Params} {Q η : ℝ}

def Nearby (x y : Space) : Prop :=
  ∀ η > 0, ∃ b δ : ℝ, dist (b,δ) (y.1,y.2.1) < η ∧
    Realizes (chosen x b δ).field
      (poincareEmbed '' (chosen x y.1 y.2.1).rootOrbit y.2.2) 3 η

lemma Splits.nearby (h : Splits p Q) (ht : Triple p Q) (hq : 1/2 < Q) :
    Nearby (base p) (vars p Q) := by
  intro η hη
  have hc : ContinuousAt (fun v : Params × ℝ => (v.1.b,v.1.δ)) (p,Q) := by
    unfold Params.b Params.δ
    fun_prop
  have he := (hc.eventually (eventually_mem_set.mpr (ball_mem_nhds (p.b,p.δ) hη))).and
    (ht.root.close_images hq ht.1 hη)
  obtain ⟨p',hp,u,hu,hh⟩ := h _ he
  refine ⟨p'.b,p'.δ,(hh 0).1.1,?_⟩
  have he' : chosen (base p) p'.b p'.δ = p' := by rw [← hp];rfl
  rw [he']
  refine ⟨fun i => p'.rootOrbit (u i),
    Params.simpleRoot.injective hu.injective (fun i => (hh i).2),?_⟩
  intro i
  have hs := (hh i).2
  exact ⟨hs.spec.1,hs.spec.2.1,(hh i).1.2 hs.root⟩

def Cycle (x y : Space) : Prop :=
  let p := chosen x y.1 y.2.1
  let Q := y.2.2
  let Γ := p.rootOrbit Q
  IsLimitCycle p.field Γ ∧ limitCycleMultiplicity p.field Γ = 3 ∧ Qmax Γ = Q ∧ Nearby x y

lemma Data.cycle (hd : Data x y) (hm : 256 ≤ M) (h : InRange ε M x y) :
    Cycle x y := by
  let p := chosen x y.1 y.2.1
  have ht : Triple p y.2.2 := h.2.2
  have hs : Splits p y.2.2 := hd.2.1
  have hq := (show 1/2 < M by linarith).trans h.2.1
  obtain ⟨hΓ,h₁,h₂⟩ := multiplicity ht hq hd.2.2.2
  exact ⟨hΓ,h₁,h₂,hs.nearby ht hq⟩

def Approaches (g : Space → Space) : Prop :=
  ∀ η > 0, ∀ᶠ x in 𝓝 (0:Space), bound x.1 x.2.1 x.2.2 = 3 →
    let p := chosen x (g x).1 (g x).2.1
    let Q := (g x).2.2
    ‖p‖ < η ∧ Q⁻¹ < η ∧ cycleHausdorffDist (p.rootOrbit Q) H < η

theorem Cutoffs.approaches (c : Cutoffs ε M) (h : ∀ᶠ s in 𝓝[>] (0:ℝ), Unique ε M (anchor s)) :
    Approaches (selection ε M) := by
  intro η hη
  obtain ⟨T,hT,ht⟩ := Params.high_close hη
  obtain ⟨a,ha,hv⟩ := Metric.mem_nhds_iff.mp ht
  filter_upwards [c.both h,c.data,close_all (lt_min hη ha) hT,width_small.eventually
    (gt_mem_nhds hη)] with x hu hd hc hw hn
  let y := selection ε M x
  let p := chosen x y.1 y.2.1
  have hy := (hu hn).chosen
  have hs := hd hn _ hy
  have hh : Tight p y.2.2 := hs.1
  obtain ⟨hp,hq⟩ := hc p y.2.2 rfl (c.pos.trans hy.2.1) hh
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp
  have hr : Triple p y.2.2 := hy.2.2
  have hm := c.large
  obtain ⟨hΓ,he⟩ := hr.root.orbit ((show 1/2 < M by linarith).trans hy.2.1).le
  exact ⟨h₁,hh.2.2.trans hw,hv (a := p) (by rwa [mem_ball,dist_zero_right]) _ hΓ
    (hΓ.above_iff.mpr (he.trans_gt hq))⟩

end CrossZero.Cusp
