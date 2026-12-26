module

public import CrossZero.UpperRegular
public import CrossZero.LVClosure

@[expose] public section

/-! All actual passages of finite interior turns are transverse,
including the ones that do not close. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {n N : ℕ} {K K' : Set BasePoint} {v c a k T : ℝ}
  {b : Chart K (n+1)} {b' : Chart K' (n+1)} {w : Weight b (N+1)} {u : Weight b' (N+1)}
  {x : Family}

lemma trans_rev {p : Params} {Q : ℝ} (h : (rev p).transShot 1 Q) : p.transShot (-1) Q := by
  have hc : CrossZero.Clear (rev p).field (upperTurn (rev p).δ Q) := by simpa using h.2.2.1
  refine ⟨h.1,by norm_num,hc.reflect,?_⟩
  rw [reflect_shot,neg_neg,h.endpoint,Params.field,Y_eval]
  have hp := h.2.2.2
  rw [h.endpoint,Params.field,Y_eval] at hp
  simpa [rev,Params.k,Params.B,Params.α,Params.b,Params.δ] using hp

theorem open_near (f : Side w c v a k T) (g : Side u c v (-a) k T) (L : ℝ) :
    ∀ᶠ x in 𝓝 (atLimit a k,T), 0 < x.1.m → L < Q c x ∧
      ((x.1.actual c).openTurn (Q c x) ↔ Both f g x) ∧
      ((x.1.actual c).passes (Q c x) ↔ (x.1.actual c).openTurn (Q c x)) := by
  have hs := (swap_c (r := 1)).continuous.tendsto (atLimit a k,T)
  rw [swap_limit] at hs
  filter_upwards [regular_near f.exit.scale a f.entrance.reg L,both_near f g,
    f.transverse,hs.eventually g.transverse] with x hr hb hf hg hm
  have ht : Both f g x → (x.1.actual c).openTurn (Q c x) := by
    intro h
    refine ⟨(hr hm).2,hf h.1,trans_rev ?_⟩
    rw [← Settings.flip_actual]
    exact hg h.2
  exact ⟨(hr hm).1,⟨fun h => (hb hm).1.mp h.passes,ht⟩,
    ⟨fun h => ht ((hb hm).1.mp h),fun h => h.passes⟩⟩

lemma center_near :
    ∀ᶠ p : Params in 𝓝 0, p.phaseDefect = 0 → p.δ = 0 → ∀ Q : ℝ, 4 ≤ Q →
      p.openTurn Q → p.FL =ᶠ[𝓝 Q] p.FR := by
  filter_upwards [Params.LV.eventually_flat,Params.eventually_small] with p hf hp he hd Q hQ ho
  have hk : 0 < 1+4*p.k := by linarith [(abs_le.mp hp.2.1).1]
  by_cases ha : p.α = 0
  · have hb : p.b = 0 := by simpa [ha] using (Params.phaseDefect_zero_iff.mp he).1
    exact ho.eventually.mono fun _ h => Params.reversible_identity ha hb hd h.passes
  exact Params.center_identity hk hd he ho
    (Params.LV.closed (Params.LV.locus_of_phase hk he ha) hf hd hQ ho)

lemma test_zero {p : Params} {Q : ℝ} (h : p.FL =ᶠ[𝓝 Q] p.FR) (d : ℝ) :
    p.D d =ᶠ[𝓝 Q] fun _ => 0 := by
  filter_upwards [h.deriv] with t ht
  rw [Params.D,ht]
  by_cases hz : deriv p.FR t = 0 <;> simp [hz]

theorem exact_center (f : Side w c v a k T) (g : Side u c v (-a) k T) :
    ∀ᶠ x in 𝓝 (atLimit a k,T), 0 < x.1.m → (x.1.actual c).phaseDefect = 0 →
      x.1.δ = 0 → (x.1.actual c).passes (Q c x) →
      (x.1.actual c).f (Q c x) = 0 ∧ ∀ d, (x.1.actual c).D d =ᶠ[𝓝 (Q c x)] fun _ => 0 := by
  have ht := ((actual_c (r := 1) c).continuous.tendsto (atLimit a k))
  rw [actual_limit] at ht
  filter_upwards [open_near f g 4,continuousAt_fst.eventually (ht.eventually center_near)]
    with x ho he hm hp hd h
  have hi := he hp hd _ (ho hm).1.le ((ho hm).2.2.mp h)
  exact ⟨sub_eq_zero.mpr hi.self_of_nhds,test_zero hi⟩

end CrossZero.UpperArc
