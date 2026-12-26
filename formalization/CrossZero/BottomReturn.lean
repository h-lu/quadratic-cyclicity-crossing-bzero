module

public import CrossZero.Slope

@[expose] public section

/-! The first return on the bottom line. Shooting backward from the
turn gives its input, shooting forward gives its output. -/

noncomputable section
open Filter Set Topology
namespace CrossZero

variable {X : QuadField} {z w w' : Plane} {S S' : Plane → Prop} {T T' : ℝ}

lemma Segment.join {γ η : ℝ → Plane} (h : Segment X γ T) (h' : Segment X η T')
    (he : γ T = η 0) :
    ∃ u, Segment X u (T+T') ∧ (∀ t ≤ T, u t = γ t) ∧ (∀ t ≥ T, u t = η (t-T)) := by
  let u : ℝ → Plane := fun t => if t ≤ T then γ t else η (t-T)
  have hl (t) (ht : t ≤ T) : u t = γ t := ite_eq_left ht
  have hr (t) (ht : T ≤ t) : u t = η (t-T) := by
    rcases ht.eq_or_lt with e|e
    · subst t
      rw [hl T le_rfl,sub_self,he]
    · exact ite_eq_right e.not_ge
  refine ⟨u,?_,hl,hr⟩
  intro t ht
  have hd (hle : T ≤ t) : HasDerivAt (fun s => η (s-T)) (X.eval (η (t-T))) t :=
    HasDerivAt.comp_sub_const t T (h' _ ⟨sub_nonneg.mpr hle,by linarith [ht.2]⟩)
  rcases lt_trichotomy t T with hlt|heq|hgt
  · rw [hl t hlt.le]
    exact (h _ ⟨ht.1,hlt.le⟩).congr_of_eventuallyEq
      (Filter.eventually_of_mem (ge_mem_nhds hlt) hl)
  · subst t
    have hl' : HasDerivWithinAt u (X.eval (u T)) (Iic T) T := by
      rw [hl T le_rfl]
      exact (h _ ⟨ht.1,le_rfl⟩).hasDerivWithinAt.congr hl (hl T le_rfl)
    have hr' : HasDerivWithinAt u (X.eval (u T)) (Ici T) T := by
      rw [hr T le_rfl]
      exact (hd le_rfl).hasDerivWithinAt.congr hr (hr T le_rfl)
    exact (hl'.union hr').hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [hr t hgt.le]
    exact (hd hgt.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (le_mem_nhds hgt) hr)

theorem FirstHit.turnaround (hl : FirstHit X z S T w)
    (hr : FirstHit ((-1:ℝ) • X) z S T' w') (hn : ¬S z) :
    FirstHit X w' S (T'+T) w := by
  obtain ⟨hT,hw,γ,hd,hz,hw',hno⟩ := hl
  obtain ⟨hT',_,η,hd',hz',hw'',hno'⟩ := hr
  obtain ⟨u,hu,h₁,h₂⟩ := hd'.unreverse.join hd (by rw [sub_self,hz',hz])
  refine ⟨add_pos hT' hT,hw,u,hu,?_,?_,?_⟩
  · rw [h₁ _ hT'.le,sub_zero,hw'']
  · rw [h₂ _ (by linarith),add_sub_cancel_left,hw']
  · intro t ht
    rcases lt_trichotomy t T' with h|h|h
    · rw [h₁ _ h.le]
      exact hno' _ ⟨sub_pos.mpr h,sub_lt_self _ ht.1⟩
    · rw [h,h₁ _ le_rfl,sub_self,hz']
      exact hn
    · rw [h₂ _ h.le]
      exact hno _ ⟨sub_pos.mpr h,by linarith [ht.2]⟩

lemma FirstHit.inter (h : FirstHit X z S T w) (hw : S' w) :
    FirstHit X z (fun z => S z ∧ S' z) T w := by
  obtain ⟨ht,hs,γ,hd,hz,he,hn⟩ := h
  exact ⟨ht,⟨hs,hw⟩,γ,hd,hz,he,fun t hi hv => hn _ hi hv.1⟩

lemma FirstHit.compare (h : FirstHit X z S T w) (h' : FirstHit X z S' T' w')
    (hw : S' w) (hw' : S w') : T = T' ∧ w = w' := by
  obtain ⟨ht,hs,γ,hd,hz,he,hn⟩ := h'
  exact (h.inter hw).unique ⟨ht,⟨hw',hs⟩,γ,hd,hz,he,fun t hi hv => hn _ hi hv.2⟩

def bottomPt (h : ℝ) : Plane := (0,h-1)
def vertical : Plane := (0,1)

@[simp] lemma q_bottomPt (h : ℝ) : q (bottomPt h) = h := by simp [q,bottomPt]
lemma bottomPt_add (h s : ℝ) : bottomPt h + s • vertical = bottomPt (h+s) := by
  ext <;> simp [bottomPt,vertical]
  ring

namespace Params
variable {p : Params} {Q : ℝ}

def roundTime (p : Params) (Q : ℝ) := (p.shot (-1) Q).1 + (p.shot 1 Q).1

theorem passes.bottom_return (h : p.passes Q) (hq : 1/2 ≤ Q) :
    FirstHit p.field (bottomPt (p.FR Q)) Bottom (p.roundTime Q) (bottomPt (p.FL Q)) := by
  apply h.hits.1.turnaround h.hits.2
  intro he
  exact hq.not_gt ((q_upperTurn _ _).symm.trans_lt he.2)

theorem openTurn.nearby_bottom_return (h : p.openTurn Q) (hq : 1/2 < Q) :
    ∀ᶠ u in 𝓝 Q, FirstHit p.field (bottomPt (p.FR u)) Bottom (p.roundTime u)
      (bottomPt (p.FL u)) := by
  filter_upwards [h.2.1.local_hits,h.2.2.local_hits,lt_mem_nhds hq] with u hl hr hu
  rw [one_smul] at hl
  exact passes.bottom_return (p := p) ⟨hl.reaches,hr.reaches⟩ (le_of_lt hu)

end Params
end CrossZero
