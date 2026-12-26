module

public import CrossZero.EquatorLeg
public import CrossZero.PeakField

@[expose] public section

/-! Actual regularity and openness at reciprocal heights near zero.
This step only needs a positive limiting equatorial force. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}

def force (c : ℝ) (p : Settings) (s : ℝ) :=
  p.k+s+Peak.n c p*s^2+Peak.b c p*Peak.d c p*s^3-Peak.B c p*Peak.d c p^2*s^4

lemma force_eq (hc : 0 < c) (hm : 0 < x.1.m) (hs : 0 < x.2) :
    force c x.1 x.2 = -((c*x.1.m)^2*x.2^2)*(x.1.actual c).Gq (top c x) := by
  have he := Peak.rest_actual hc hm (one_div_pos.mpr hs)
  rw [force,top]
  unfold Peak.rest at he
  field_simp at he ⊢
  linear_combination he

lemma top_pos (hc : 0 < c) (hm : 0 < x.1.m) (hs : 0 < x.2) : 0 < top c x := by
  unfold top;positivity

lemma top_deriv (hc : 0 < c) (hm : 0 < x.1.m) (hs : 0 < x.2) :
    ∃ d < 0, HasDerivAt (fun t => top c (x.1,t)) d x.2 := by
  have h := ((hasDerivAt_const x.2 (1:ℝ)).div (hasDerivAt_id' x.2) hs.ne').div_const
    ((c*x.1.m)^2)
  exact ⟨_,by simp only [zero_mul,one_mul,zero_sub];exact
    div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity)) (by positivity),h⟩

lemma high (hc : 0 < c) (a L : ℝ) :
    ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 →
      L < top c x ∧ (x.1.actual c).regular (top c x) := by
  have hf : ContinuousAt (fun x : Family => force c x.1 x.2) (tip a) := by
    have hn : Continuous (fun x : Family => Peak.n c x.1) := by
      unfold Peak.n Peak.d Settings.a Settings.m Settings.δ;fun_prop
    have hb : Continuous (fun x : Family => Peak.b c x.1) := by
      unfold Peak.b Settings.m Settings.b;fun_prop
    have hd : Continuous (fun x : Family => Peak.d c x.1) := by
      unfold Peak.d Settings.m Settings.δ;fun_prop
    have hB : Continuous (fun x : Family => Peak.B c x.1) := by
      unfold Peak.B Settings.g;fun_prop
    exact (((continuousAt_fst.snd.fst.fst.add continuousAt_snd).add
      (hn.continuousAt.mul (continuousAt_snd.pow 2))).add
        ((hb.continuousAt.mul hd.continuousAt).mul (continuousAt_snd.pow 3))).sub
      ((hB.continuousAt.mul (hd.continuousAt.pow 2)).mul (continuousAt_snd.pow 4))
  have hl : ContinuousAt (fun x : Family => L*(c*x.1.m)^2*x.2) (tip a) := by
    unfold Settings.m;fun_prop
  filter_upwards [hf.eventually (lt_mem_nhds (show 0 < force c (ref a) 0 by simp [force,ref,atLimit,Settings.k])),
    hl.eventually (gt_mem_nhds (show L*(c*(ref a).m)^2*0 < 1 by simp))]
    with x hx hy hm hs
  rw [force_eq hc hm hs] at hx
  exact ⟨(lt_div_iff₀ (by positivity : 0 < (c*x.1.m)^2)).mpr ((lt_div_iff₀ hs).mpr hy),
    top_pos hc hm hs,neg_of_mul_pos_right hx (neg_nonpos.mpr (by positivity))⟩

def PairAt (w : Weight b (N+1)) (c v : ℝ) (f : Leg w c v a) (g : Leg w c v (-a))
    (x : Family) :=
  Moving w c v x.1 (fun t => top c (x.1,t)) id (fun t => f.L (x.1,t))
    (fun t => g.L (x.1.flip,t)) (fun t => f.rate (x.1,t)) (fun t => g.rate (x.1.flip,t)) x.2

variable (f : Leg w c v a) (g : Leg w c v (-a))

lemma near :
    ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 → PairAt w c v f g x := by
  filter_upwards [f.gate,(swap_t a).eventually g.gate,f.motion,(swap_t a).eventually g.motion]
    with x hl hr hl' hr' hm hs
  exact ⟨⟨hl hm hs,hr hm hs⟩,(hl' hs).1,(hr' hs).1,top_deriv f.station.exit.scale hm hs⟩

include f g in
lemma open_near (L : ℝ) : ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 →
    L < top c x ∧ ((x.1.actual c).passes (top c x) ↔ (x.1.actual c).openTurn (top c x)) := by
  filter_upwards [high f.station.exit.scale a L,near f g] with x hx hy hm hs
  exact ⟨(hx hm hs).1,(hy hm hs).gates.open_iff (hx hm hs).2⟩

end CrossZero.UpperArc.Equator
