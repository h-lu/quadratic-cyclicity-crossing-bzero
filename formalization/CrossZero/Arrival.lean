module

public import CrossZero.FirstHit

@[expose] public section

attribute [local instance 2000] CrossZero.QuadField.toEuclid._proof_2

/-! The two shooting functions in §2.3. Their values are determined
by the ODE. Statements about them explicitly specify their domain. -/

noncomputable section
open Filter Set Topology
namespace CrossZero

variable {X : QuadField} {z w : Plane} {S : Plane → Prop} {T : ℝ}

/-- The support of this deterministic choice is precisely the set of
initial conditions where a first positive hit exists. -/
def Reaches (X : QuadField) (z : Plane) (S : Plane → Prop) : Prop :=
  ∃ u : ℝ × Plane, FirstHit X z S u.1 u.2

def hit (X : QuadField) (z : Plane) (S : Plane → Prop) : ℝ × Plane := by
  classical
  exact if h : Reaches X z S then h.choose else 0

lemma Reaches.spec (h : Reaches X z S) :
    FirstHit X z S (hit X z S).1 (hit X z S).2 := by
  unfold hit
  rw [dite_eq_left h]
  exact h.choose_spec

lemma FirstHit.reaches (h : FirstHit X z S T w) : Reaches X z S := ⟨(T,w),h⟩

lemma FirstHit.eq_hit (h : FirstHit X z S T w) : hit X z S = (T,w) := by
  obtain ⟨ht,hw⟩ := h.reaches.spec.unique h
  exact Prod.ext ht hw

/-- The closed version is used to control the endpoint of the bottom section
under variation. It can be excluded away from the final time on high orbits. -/
def ClosedBottom (z : Plane) : Prop := z.1 = 0 ∧ q z ≤ 1/2

def Clear (X : QuadField) (z : Plane) : Prop :=
  ∃ T > 0, ∃ γ, Segment X γ T ∧ γ 0 = z ∧ Bottom (γ T) ∧
    ∀ t ∈ Ico 0 T, ¬ClosedBottom (γ t)

lemma Clear.reaches (h : Clear X z) : Reaches X z Bottom := by
  obtain ⟨T,hT,γ,hd,hz,hw,hn⟩ := h
  exact ⟨(T,γ T),hT,hw,γ,hd,hz,rfl,fun t ht he => hn t ⟨ht.1.le,ht.2⟩ ⟨he.1,he.2.le⟩⟩

theorem IsMinimalPeriodParam.clear_pair {Γ : Orbit} {γ : ℝ → Plane}
    (h : IsMinimalPeriodParam X Γ γ T) (hz : ¬ClosedBottom (γ 0))
    (hu : ∃! w, w ∈ Γ ∧ Bottom w) (he : ∀ w ∈ Γ, w.1 = 0 → q w ≠ 1/2) :
    Clear X (γ 0) ∧ Clear ((-1:ℝ) • X) (γ 0) ∧
      (hit X (γ 0) Bottom).2 = (hit ((-1:ℝ) • X) (γ 0) Bottom).2 ∧
      (hit X (γ 0) Bottom).1 + (hit ((-1:ℝ) • X) (γ 0) Bottom).1 = T := by
  obtain ⟨s,⟨hs,hb⟩,hu'⟩ := h.unique_time hu
  have hs' : 0 < s := hs.1.lt_of_ne (by
    intro e
    apply hz
    rw [e]
    exact ⟨hb.1,hb.2.le⟩)
  have hn (t : ℝ) (ht : t ∈ Ico 0 T) (hnt : t ≠ s) : ¬ClosedBottom (γ t) :=
    fun ht' => hnt (hu' t ⟨ht,ht'.1,ht'.2.lt_of_ne (he _ (h.mem t) ht'.1)⟩)
  have hd : Segment X γ s := fun t _ => h.2.1 t
  have hn₁ (t) (ht : t ∈ Ico 0 s) : ¬ClosedBottom (γ t) :=
    hn _ ⟨ht.1,ht.2.trans hs.2⟩ ht.2.ne
  let η := fun t => γ (T-t)
  have hz' : η 0 = γ 0 := by simpa [η] using h.at_period
  have hw : η (T-s) = γ s := by simp [η]
  have hd' : Segment ((-1:ℝ) • X) η (T-s) :=
    fun t ht => (show Segment X γ T from fun u _ => h.2.1 u).reverse _
      ⟨ht.1,ht.2.trans (sub_le_self _ hs.1)⟩
  have hn₂ (t) (ht : t ∈ Ico 0 (T-s)) : ¬ClosedBottom (η t) := by
    rcases ht.1.eq_or_lt with e|e
    · rwa [← e,hz']
    exact hn _ ⟨by linarith [ht.2],by linarith⟩ (by linarith [ht.2])
  have hpos := sub_pos.mpr hs.2
  have h₁ : FirstHit X (γ 0) Bottom s (γ s) :=
    ⟨hs',hb,γ,hd,rfl,rfl,fun t ht hh => hn₁ t ⟨ht.1.le,ht.2⟩ ⟨hh.1,hh.2.le⟩⟩
  have h₂ : FirstHit ((-1:ℝ) • X) (γ 0) Bottom (T-s) (γ s) :=
    ⟨hpos,hb,η,hd',hz',hw,fun t ht hh => hn₂ t ⟨ht.1.le,ht.2⟩ ⟨hh.1,hh.2.le⟩⟩
  rw [h₁.eq_hit,h₂.eq_hit]
  exact ⟨⟨s,hs',γ,hd,rfl,hb,hn₁⟩,⟨T-s,hpos,η,hd',hz',hw.symm ▸ hb,hn₂⟩,rfl,
    add_sub_cancel _ _⟩

namespace Params

def shot (p : Params) (σ Q : ℝ) : ℝ × Plane :=
  hit (σ • p.field) (upperTurn p.δ Q) Bottom

def arrival (p : Params) (σ Q : ℝ) : ℝ := q (p.shot σ Q).2

def FL (p : Params) := p.arrival 1
def FR (p : Params) := p.arrival (-1)
def f (p : Params) (Q : ℝ) := p.FL Q - p.FR Q

/-- The height-coordinate logarithmic derivative test. The scale d is held fixed. -/
def D (p : Params) (d Q : ℝ) := d * Real.log (deriv p.FL Q / deriv p.FR Q)

def regular (p : Params) (Q : ℝ) : Prop := 0 < Q ∧ p.Gq Q < 0

def passes (p : Params) (Q : ℝ) : Prop :=
  Reaches p.field (upperTurn p.δ Q) Bottom ∧
  Reaches ((-1:ℝ) • p.field) (upperTurn p.δ Q) Bottom

def clearPasses (p : Params) (Q : ℝ) : Prop :=
  Clear p.field (upperTurn p.δ Q) ∧ Clear ((-1:ℝ) • p.field) (upperTurn p.δ Q)

lemma clearPasses.passes {p : Params} {Q : ℝ} (h : p.clearPasses Q) : p.passes Q :=
  ⟨h.1.reaches,h.2.reaches⟩

lemma shot_spec {p : Params} {σ Q : ℝ} (h : Reaches (σ • p.field) (upperTurn p.δ Q) Bottom) :
    FirstHit (σ • p.field) (upperTurn p.δ Q) Bottom (p.shot σ Q).1 (0,p.arrival σ Q - 1) := by
  have he : (0,p.arrival σ Q - 1) = (p.shot σ Q).2 := by
    apply Prod.ext
    · exact h.spec.2.1.1.symm
    · simp [arrival,q]
  rw [he]
  exact h.spec

lemma passes.hits {p : Params} {Q : ℝ} (h : p.passes Q) :
    FirstHit p.field (upperTurn p.δ Q) Bottom (p.shot 1 Q).1 (0,p.FL Q - 1) ∧
    FirstHit ((-1:ℝ) • p.field) (upperTurn p.δ Q) Bottom (p.shot (-1) Q).1 (0,p.FR Q - 1) := by
  have h₁ := shot_spec (p := p) (σ := 1) (Q := Q) (by simpa using h.1)
  rw [one_smul] at h₁
  exact ⟨h₁,shot_spec h.2⟩

end Params
end CrossZero
