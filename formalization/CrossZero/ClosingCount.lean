module

public import CrossZero.CommonPassage
public import CrossZero.CountedRolle

@[expose] public section

/-! Counted Rolle on the closed span of arbitrary high closing
turns. Neither an interval of definition nor a search radius in the
section is an input. Even a single multiple endpoint is allowed. -/

noncomputable section
open Set Filter Topology
namespace CrossZero.Params

theorem high_counted_rolle :
    ∀ᶠ p : Params in 𝓝 0, ∀ d : ℝ, d ≠ 0 → ∀ s : Finset ℝ, s.Nonempty →
    (∀ x ∈ s, 256 < x ∧ p.root x) →
    ∃ a ∈ s, ∃ b ∈ s, a ≤ b ∧ (∀ x ∈ s, x ∈ Icc a b) ∧
      (∀ Q ∈ Icc a b, p.openTurn Q) ∧
      ∃ u : Finset ℝ, (∀ y ∈ u, y ∈ Icc a b ∧ p.D d y = 0) ∧
        ∑ x ∈ s, zeroOrder p.f x ≤ (∑ y ∈ u, zeroOrder (p.D d) y) + 1 := by
  filter_upwards [common_passage] with p hp d hd s hn hs
  have ha := s.min'_mem hn
  have hb := s.max'_mem hn
  have hab := s.le_max' _ ha
  have h := hp _ _ (hs _ ha).1 hab (hs _ ha).2 (hs _ hb).2
  have hi : ∀ x ∈ s, x ∈ Icc (s.min' hn) (s.max' hn) :=
    fun _ hx => ⟨s.min'_le _ hx,s.le_max' _ hx⟩
  exact ⟨_,ha,_,hb,hab,hi,h,shooting_rolle ordConnected_Icc h hd s
    (fun x hx => ⟨hi _ hx,(hs x hx).2.2.2⟩)⟩

/-- Crossing a claimed tube bound forces at least m critical zeros,
with orders, between two isolated closing turns in the very same field. -/
theorem critical_witness {M : ℝ} (hM : 256 ≤ M) :
    ∀ᶠ p : Params in 𝓝 0, ∀ m : ℕ, m < N p.field H (captureRadius M) →
    ∀ d : ℝ, d ≠ 0 →
      ∃ a b, M < a ∧ a ≤ b ∧ p.root a ∧ p.root b ∧ IsolatedZero p.f a ∧
        IsolatedZero p.f b ∧ (∀ Q ∈ Icc a b, p.openTurn Q) ∧
        ∃ u : Finset ℝ, (∀ y ∈ u, y ∈ Icc a b ∧ p.D d y = 0) ∧
          m ≤ ∑ y ∈ u, zeroOrder (p.D d) y := by
  filter_upwards [high_counted_rolle,tube_le_high (show 64 ≤ M by linarith)] with p h ht m hm d hd
  have hn := not_le.mpr (hm.trans_le ht)
  rw [isolatedMass_le_iff] at hn
  push Not at hn
  obtain ⟨s,hs,hl⟩ := hn
  have hne : s.Nonempty := by
    by_contra! e
    simp [e] at hl
  obtain ⟨a,ha,b,hb,hab,_,ho,u,hu,hc⟩ :=
    h d hd s hne fun x hx => ⟨hM.trans_lt (hs x hx).1,(hs x hx).2.1⟩
  exact ⟨a,b,(hs _ ha).1,hab,(hs _ ha).2.1,(hs _ hb).2.1,(hs _ ha).2.2,(hs _ hb).2.2,
    ho,u,hu,le_of_not_gt fun hlt => hlt.not_ge ((ENat.lt_add_one_iff (ne_of_lt
      (hlt.trans (ENat.natCast_lt_top m)))).mp (hl.trans_le hc))⟩

end CrossZero.Params
