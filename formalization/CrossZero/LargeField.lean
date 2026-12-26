module

public import CrossZero.LargePhase

@[expose] public section

/-! Large ordinary zeros in the physical field. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Far
open Horizontal
variable {N : ℕ} {v c a k T M β : ℝ} {x : Data}
  {b : Chart (outer M) (2+1)} {w : Weight b (N+1)}

lemma directed {f : Side w c v a k T} {g : Side w c v (-a) k T}
    (hx : cone x) (hB : Bstar (read c x).k < (read c x).B)
    (h : Both f g (zoom (unpack x))) (hn : x.1.1.2 * Ncomp f g x < 0) :
    (read c x).directed (heightQ c (unpack x)) := by
  have hs : 0 < H c x := mul_pos f.exit.scale hx.1
  have hm := mul_pos hs hx.2
  obtain ⟨d,hd,he⟩ := h.numerator_sign (z := unpack x) hx.1
  apply Params.directed.of_scale (d := scaleD c (unpack x)) (pow_pos hs 2)
  change (read c x).signedPhase * deriv ((field c (unpack x)).D _) _ < 0
  rw [Params.signedPhase,read_α,he]
  convert mul_neg_of_pos_of_neg (mul_pos (mul_pos hm (sub_pos.mpr hB)) hd) hn using 1
  simp only [Ncomp,Function.comp_apply,m]
  ring

theorem near (hb : |β| < 2) (hM : Fits M a k) (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ∀ᶠ x in 𝓝 (ref a k β T), cone x →
      let p := read c x
      let Q := heightQ c (unpack x)
      Bstar p.k < p.B ∧ p.openTurn Q ∧
        (0 < p.phaseDefect → |p.δ| ≤ p.phaseDefect → p.D 1 Q = 0 → p.directed Q) := by
  have hf : Tendsto unpack (𝓝 (ref a k β T)) (𝓝 ((0:ℝ),preset a k β,T)) :=
    (unpack_c (r := 1)).continuous.tendsto _
  obtain ⟨C,_,hv⟩ := (preset_far a k hb).estimate hM f g
  have ht := (zoom_c (s := 1)).continuous.continuousAt.tendsto.comp hf
  rw [zoom_zero (p := preset a k β) rfl] at ht
  filter_upwards [direction hb hM f g,hf.eventually hv,phase_near f.exit.scale a k β T,
    ht.eventually (open_near f g 0)] with x hn hv' hp ho hx
  have hl := (hv' hx.1 hx.2 rfl).1
  have hop := (ho (mul_pos hx.1 hx.2)).2.1.mpr hl
  obtain ⟨hB,hp'⟩ := hp hx
  simp only [Function.comp_apply,actual_zoom] at hop
  refine ⟨hB,hop,fun h₁ h₂ hz => directed hx hB hl (hn hx ?_ (h₂.trans hp') ?_)⟩
  · exact pos_of_mul_pos_right (h₁.trans_le hp') (mul_pos f.exit.scale hx.1).le
  · rw [testD,Params.D_factor]
    exact mul_eq_zero_of_right _ hz

end CrossZero.UpperArc.Far
