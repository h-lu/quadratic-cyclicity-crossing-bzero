module

public import CrossZero.LoopOrbit

@[expose] public section

/-! Cut a true shot at a point above the bottom and record both
images. The inverse implication keeps all intermediate points. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Transition
open Saddle
variable {X : QuadField} {S T : Orbit} {p : Params} {z w b : Plane}
variable {v t u h a c ε Q : ℝ} {γ η : ℝ → Plane}

def leg (X : QuadField) (z : Plane) : Orbit :=
  trajectory (X,z) (bottomHit (X,z)).1 '' Icc 0 (bottomHit (X,z)).1

def AboveTrace (X : QuadField) (z w : Plane) (S : Orbit) :=
  ∃ R > 0, ∃ γ, Segment X γ R ∧ γ 0 = z ∧ γ R = w ∧
    (∀ t ∈ Icc 0 R, 1 < q (γ t)) ∧ S = γ '' Icc 0 R

lemma leg_image (hd : Segment X γ t) (hz : γ 0 = z)
    (ht : (bottomHit (X,z)).1 = t) : leg X z = γ '' Icc 0 t := by
  rw [leg,ht]
  exact image_congr (fun s hs => trajectory_eq (x := (X,z)) hd hz _ hs)

lemma leg_spec (h : Reaches X z Bottom) :
    ∃ γ, Segment X γ (bottomHit (X,z)).1 ∧ γ 0 = z ∧
      γ (bottomHit (X,z)).1 = (bottomHit (X,z)).2 ∧ leg X z = γ '' Icc 0 (bottomHit (X,z)).1 := by
  obtain ⟨γ,hd,hz,he,_⟩ := h.spec.2.2
  exact ⟨γ,hd,hz,he,leg_image hd hz rfl⟩

lemma leg_compact (h : Reaches X z Bottom) : IsCompact (leg X z) := by
  obtain ⟨γ,hd,_,_,he⟩ := leg_spec h
  rw [he]
  exact isCompact_Icc.image_of_continuousOn hd.continuousOn

lemma Past.leg (h : Past X z w S) (hr : Reaches X w Bottom) :
    Past X z (bottomHit (X,w)).2 (S ∪ Transition.leg X w) := by
  obtain ⟨γ,hd,hz,hf,he⟩ := leg_spec hr
  rw [← hf,he]
  exact h.append hr.spec.1 hd hz

lemma AboveTrace.join (h : AboveTrace X z w S) (hw : Reaches X w Bottom) :
    leg X z = S ∪ leg X w := by
  obtain ⟨R,hR,γ,hd,rfl,rfl,hh,rfl⟩ := h
  let T := (bottomHit (X,γ R)).1
  have ht : 0 < T := hw.spec.1
  have hv : ∀ s ∈ Icc 0 R, ¬ Bottom (γ s) := fun s hs h => by linarith [hh s hs,h.2]
  have he : (bottomHit (X,γ 0)).1 = R+T :=
    congrArg Prod.fst (prepend_hit hR hd hv hw.spec).eq_hit
  obtain ⟨η,hη,h₀,_,hy⟩ := leg_spec hw
  obtain ⟨f,hf,hl,hr⟩ := hd.join hη h₀.symm
  rw [leg_image hf (hl 0 hR.le) he,hy]
  change f '' Icc 0 (R+T) = γ '' Icc 0 R ∪ η '' Icc 0 T
  ext x
  constructor
  · rintro ⟨s,hs,rfl⟩
    rcases le_total s R with h|h
    · exact Or.inl ⟨s,⟨hs.1,h⟩,(hl s h).symm⟩
    exact Or.inr ⟨s-R,⟨sub_nonneg.mpr h,by linarith [hs.2]⟩,(hr s h).symm⟩
  rintro (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
  · exact ⟨s,⟨hs.1,by linarith [hs.2]⟩,hl s hs.2⟩
  exact ⟨s+R,⟨add_nonneg hs.1 hR.le,by linarith [hs.2]⟩,
    by rw [hr _ (le_add_of_nonneg_left hs.1),add_sub_cancel_right]⟩

def part (p : Params) (Q : ℝ) := leg p.field (upperTurn p.δ Q)

lemma leg_eq_arc {σ : ℝ} (h : FirstHit (σ • p.field) (upperTurn p.δ Q) Bottom
    (p.shot σ Q).1 b) :
    leg (σ • p.field) (upperTurn p.δ Q) = p.arc σ Q '' Icc (0:ℝ) 1 := by
  obtain ⟨ht,_,γ,hγ,hz,_,_⟩ := h
  rw [leg_image hγ hz rfl]
  exact Params.arc_image (p := p) hγ hz ht

lemma part_flip (h : p.root Q) :
    Params.reflect '' part (rev p) Q = leg ((-1:ℝ) • p.field) (upperTurn p.δ Q) := by
  have hv := reflect_hit h.2.1.hits.2
  rw [neg_neg,one_smul] at hv
  obtain ⟨ht,hb,γ,hγ,hz,he,hn⟩ := hv
  have hd : Segment ((-1:ℝ) • p.field) (Params.reflect ∘ γ) (p.shot (-1) Q).1 := by
    intro t h
    simpa only [rev_rev] using! reflect_deriv (p := rev p) (σ := 1)
      (by rw [one_smul];exact hγ t h)
  have h₀ : (Params.reflect ∘ γ) 0 = upperTurn p.δ Q := by
    simp [hz,Params.reflect,upperTurn,neg_div,show (rev p).δ = -p.δ from rfl]
  have hv : FirstHit (rev p).field (upperTurn (rev p).δ Q) Bottom (p.shot (-1) Q).1
      (0,p.FR Q-1) := ⟨ht,hb,γ,hγ,hz,he,hn⟩
  have htime := congrArg Prod.fst hv.eq_hit
  rw [part,leg_image hγ hz htime,leg_image hd h₀ rfl,image_image]
  rfl

lemma parts (h : p.root Q) (hq : 1/2 ≤ Q) :
    p.rootOrbit Q = part p Q ∪ Params.reflect '' part (rev p) Q := by
  have he := leg_eq_arc (p := p) (σ := 1) (Q := Q) (b := (0,p.FL Q-1)) (by
    rw [one_smul];exact h.2.1.hits.1)
  rw [one_smul] at he
  rw [part_flip h,leg_eq_arc (p := p) (σ := -1) (Q := Q) h.2.1.hits.2,part,he]
  ext z
  rw [h.cover hq z]
  simp only [mem_insert_iff,mem_singleton_iff,or_and_right,exists_or,exists_eq_left,
    mem_union,mem_image]

end CrossZero.Transition
