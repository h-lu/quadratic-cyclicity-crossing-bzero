module

public import CrossZero.AnchorRegular

@[expose] public section

/-! The four sides of the physical shooting rectangle. The two
vertical sides control D, and the time sides control its Q derivative. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}
open Mixed
variable {σ : Space → ℝ} {x : Plane} {n : ℕ}
variable {y : ι → Plane}

def boundary (f : Shot w c v 1 J) (σ : Space → ℝ) (h : ℝ) (n : ℕ) (x : Plane) :=
  (x.1 = h^3 → 0 < score f σ h x) ∧ (x.1 = last n h → score f σ h x < 0)

lemma OnGraph.bound (r : OnGraph f g σ h x) (hn : Signs f g n (pack c σ h x)) :
    boundary f σ h n x := by
  have hp := r.pass
  rw [← pack_zoom] at hp
  obtain ⟨d,hd,he⟩ := hp.numerator_sign (z := pack c σ h x) (div_pos r.scale f.exit.scale)
  rw [pack_field f.exit.scale,pack_scale f.exit.scale,pack_zoom,Params.D_deriv_factor] at he
  change h^2 * score f σ h x = d * numerator f g (pack c σ h x) at he
  have hk : c*(pack c σ h x).1 = h := mul_div_cancel₀ h f.exit.scale.ne'
  rw [Signs,hk] at hn
  exact ⟨fun hh => pos_of_mul_pos_right (he.trans_gt (mul_pos hd (hn.1 hh.le))) (sq_nonneg h),
    fun hh => neg_of_mul_neg_right (he.trans_lt (mul_neg_of_pos_of_neg hd (hn.2 hh.ge)))
      (sq_nonneg h)⟩

structure Rectangle (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (σ : Space → ℝ)
    (h l u ε M : ℝ) (n : ℕ) : Prop where
  length : h^3 < last n h
  width : l < u
  sides : ∀ t ∈ band n h, 0 < eqD f σ h (t,l) ∧ eqD f σ h (t,u) < 0
  inside : ∀ x ∈ band n h ×ˢ Icc l u, OnGraph f g σ h x ∧
    ‖P c σ h x‖ < ε ∧ M < Q f σ h x ∧ boundary f σ h n x

lemma sides (a : Graph f g σ) (hM : Fits B₀ 1 (-1)) (q : Bracket l u) (hn : 0 < n) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ band n h, 0 < eqD f σ h (t,l) ∧ eqD f σ h (t,u) < 0 := by
  apply Peak.by_ultra_forall
  intro U hU T ht
  have hi (β : ℝ) : InBand (U : Filter ℝ) id (fun h => (T h,β)) β n :=
    ⟨tendsto_id.mono_left hU,tendsto_const_nhds,ht,hn⟩
  filter_upwards [((hi l).comparison a hM q.2.1).eventually (lt_mem_nhds q.2.2.2.1),
    ((hi u).comparison a hM q.2.2.1).eventually (gt_mem_nhds q.2.2.2.2)] with h hl hu
  exact ⟨pos_of_mul_pos_right hl (sq_nonneg h),neg_of_mul_neg_right hu (sq_nonneg h)⟩

lemma rectangle (a : Graph f g σ) (hM : Fits B₀ 1 (-1)) (q : Bracket l u)
    (hn : powerAt f < n) (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Rectangle f g σ h l u ε M n := by
  have hv : 0 < n := by exact_mod_cast (zero_lt_one.trans ((power_gt f).trans hn))
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ band n h ×ˢ Icc l u, OnGraph f g σ h x ∧
      ‖P c σ h x‖ < ε ∧ M < Q f σ h x ∧ boundary f σ h n x := by
    apply Peak.by_ultra_forall
    intro U hU y hy
    obtain ⟨β,hb,hβ⟩ := ultra_limit (f := fun h => (y h).2) isCompact_Icc
      (hy.mono fun _ h => h.2)
    have e : InBand (U : Filter ℝ) id y β n :=
      ⟨tendsto_id.mono_left hU,hβ,hy.mono fun _ h => h.1,hv⟩
    have hi := q.interior hb
    filter_upwards [e.regular a hM hi,(e.fields a).norm.eventually
      (gt_mem_nhds (by simpa : ‖(0:Params)‖ < ε)),
      ((e.approach a).height f).eventually (eventually_gt_atTop M),
      (e.approach a).signs f g hi hn] with h hr hp ht hs
    rw [pack_zoom] at ht
    exact ⟨hr,hp,ht,hr.bound hs⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,sides a hM q hv,hh] with h he hs hi
  exact ⟨band_nonempty hv he,q.1,hs,hi⟩

end CrossZero.Cusp.Anchor
