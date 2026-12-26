module

public import CrossZero.AnchorTerms

@[expose] public section

/-! Polynomial barriers for the ramified time. No inverse at the
saddle is taken and no rate of approach of a candidate is assumed. -/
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

variable {n : ℕ}

def last (n : ℕ) (h : ℝ) := h^((n:ℝ)⁻¹)
def band (n : ℕ) (h : ℝ) := Icc (h^3) (last n h)

lemma last_eq (hn : 0 < n) (hh : 0 ≤ h) : last n h ^ n = h :=
  Real.rpow_inv_natCast_pow hh hn.ne'

lemma last_limit (hn : 0 < n) : Tendsto (last n) (𝓝 0) (𝓝 0) := by
  have he := inv_pos.mpr (show 0 < (n:ℝ) by exact_mod_cast hn)
  unfold last
  simpa only [Real.zero_rpow he.ne'] using! Real.continuousAt_rpow_const 0 (n:ℝ)⁻¹ (Or.inr he.le)
    |>.tendsto

lemma band_nonempty (hn : 0 < n) (hh : h ∈ Ioo (0:ℝ) 1) : h^3 < last n h := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [last,← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_gt hh.1 hh.2
    ((inv_le_one_of_one_le₀ hp).trans_lt (by norm_num))

lemma low_sign {A B P : ℝ} (hh : 0 < h) (hb : 0 < B) (he : h*B < A) (hp : P ≤ h^3) :
    0 < h^2*A-P*B := by
  linarith only [mul_le_mul_of_nonneg_right hp hb.le,mul_lt_mul_of_pos_left he (sq_pos_of_pos hh)]

lemma high_sign {A B P : ℝ} (hh : 0 < h) (hb : 0 < B) (he : h*A < B) (hp : h ≤ P) :
    h^2*A-P*B < 0 := by
  linarith only [mul_le_mul_of_nonneg_right hp hb.le,mul_lt_mul_of_pos_left he hh]

def Signs (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (n : ℕ) (z : Zoom) :=
  (z.2.2 ≤ (c*z.1)^3 → 0 < numerator f g z) ∧
  (last n (c*z.1) ≤ z.2.2 → numerator f g z < 0)

lemma Approach.signs [NeBot F] (e : Approach F Z (face β)) (f : Shot w c v 1 J)
    (g : Shot w c v (-1) J) (hb : β ∈ domain) (hn : powerAt f < n) :
    ∀ᶠ i in F, Signs f g n (Z i) := by
  have hnp : 0 < n := by exact_mod_cast (zero_lt_one.trans ((power_gt f).trans hn))
  filter_upwards [e.term_bounds f g hb,e.point,e.lim.snd_nhds.snd_nhds.eventually
    (gt_mem_nhds zero_lt_one),(e.exp_limit f).eventually (Ioo_mem_nhds (power_gt f) hn)]
    with i ⟨_,hB,hA,hB'⟩ ⟨hr,_,ht⟩ hu hv
  have hh := mul_pos f.exit.scale hr
  rw [Signs,num_eq f g ht,pow_eq f ht,scaleD]
  constructor
  · intro hi
    apply low_sign hh hB hA
    exact (Real.rpow_le_rpow_of_exponent_ge ht hu.le hv.1.le).trans
      ((Real.rpow_one _).trans_le hi)
  intro hi
  apply high_sign hh hB hB'
  have hl := pow_le_pow_left₀ (Real.rpow_nonneg hh.le _) hi n
  rw [Real.rpow_inv_natCast_pow hh.le hnp.ne'] at hl
  exact hl.trans (by rw [← Real.rpow_natCast]
                     exact Real.rpow_le_rpow_of_exponent_ge ht hu.le hv.2.le)

lemma Candidates.window [NeBot F] (e : Candidates f g F Z β)
    (hb : β ∈ domain) (hn : powerAt f < n) :
    ∀ᶠ i in F, (c*(Z i).1)^3 < (Z i).2.2 ∧ (Z i).2.2 < last n (c*(Z i).1) := by
  filter_upwards [e.signs f g hb hn,e.num] with i hi hh
  exact ⟨lt_of_not_ge fun hu => hh.not_gt (hi.1 hu),lt_of_not_ge fun hu => hh.not_lt (hi.2 hu)⟩

lemma Candidates.located [NeBot F] (e : Candidates f g F Z β) (hM : Fits B₀ 1 (-1))
    (hs : b.Slow c) (q : Bracket l u) (hn : powerAt f < n) :
    β ∈ Ioo l u ∧ ∀ᶠ i in F, (Z i).2.2 ∈ band n (c*(Z i).1) := by
  have hb := e.interior hM hs
  have hi := e.window hb hn
  have hm := moderate_of_cube c e.lim ((e.point.and hi).mono fun _ hh =>
    ⟨mul_pos f.exit.scale hh.1.1,hh.2.1.le⟩)
  have he := tendsto_nhds_unique_of_eventuallyEq (e.comparison f g hM hb hm)
    tendsto_const_nhds e.zero
  exact ⟨q.trap hb he,hi.mono fun _ hh => ⟨hh.1.le,hh.2.le⟩⟩

end CrossZero.Cusp.Anchor
