module

public import CrossZero.ExitLanding
public import CrossZero.BottomReturn

@[expose] public section

/-! Join three true segments and prove that the result is the first
hit used in the shooting definition. -/
noncomputable section
open Filter Set Topology
namespace CrossZero.Saddle

variable {d U : ℝ} {p : Params} {a b : Plane} {Q : ℝ}

lemma prepend_hit {X : QuadField} {T R : ℝ} {γ : ℝ → Plane}
    (ht : 0 < T) (hd : Segment X γ T)
    (hc : ∀ s ∈ Icc 0 T, ¬ Bottom (γ s))
    (hf : FirstHit X (γ T) Bottom R b) : FirstHit X (γ 0) Bottom (T+R) b := by
  obtain ⟨hr,hb,η,hη,h0,h1,hn⟩ := hf
  obtain ⟨z,hz,hl,hu⟩ := hd.join hη h0.symm
  refine ⟨add_pos ht hr,hb,z,hz,hl 0 ht.le,?_,?_⟩
  · rw [hu _ (by linarith),add_sub_cancel_left,h1]
  intro t hs
  rcases le_or_gt t T with h|h
  · rw [hl _ h]; exact hc _ ⟨hs.1.le,h⟩
  rw [hu _ h.le]
  exact hn _ ⟨sub_pos.mpr h,by linarith [hs.2]⟩

theorem to_arrival (hf : FromTop p a Q) (hs : LeftSegment p a b)
    (hc : Clear p.field b) :
    p.FL Q = q (bottomHit (p.field,b)).2 := by
  obtain ⟨R,hR,η,hη,ha,hb,hn⟩ := hs
  have h1 : FirstHit p.field (η R) Bottom (bottomHit (p.field,b)).1 (bottomHit (p.field,b)).2 :=
    hb.symm ▸ hc.reaches.spec
  have h2 := prepend_hit hR hη (fun s hs' h => (hn s hs').ne h.1) h1
  obtain ⟨T,hT,γ,hγ,h0,hend,he⟩ := hf
  have hh : (fun t => γ (T-t)) T = η 0 := by simp [h0,ha]
  rw [← hh] at h2
  have h3 := prepend_hit hT hγ.unreverse (fun s hs' h =>
    (he (T-s) ⟨sub_nonneg.mpr hs'.2,sub_le_self _ hs'.1⟩).2 ⟨h.1,h.2.le⟩) h2
  simp only [sub_zero,hend] at h3
  rw [Params.FL,Params.arrival,Params.shot,one_smul,h3.eq_hit]

theorem Exit.arrival {c : Form d} (e : Exit c U) :
    ∀ᶠ z in 𝓝 (ref d,(0:ℝ)), ∀ a Q,
      FromTop z.1 a Q → LeftSegment z.1 a (c.leave U z) → z.1.FL Q = e.floor z := by
  filter_upwards [e.first] with z hz a Q hf hs
  exact to_arrival hf hs hz

end CrossZero.Saddle
