module

public import CrossZero.PeakSlowCritical

@[expose] public section

/-! Divide by the asymmetry first, then by the small time coordinate.
This avoids a lower bound for either endpoint denominator. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

variable {β : ℝ} {Y R : ι → ℝ} {y : ℝ}


lemma lift_quotient {q : ι → ℝ → ℝ} {l : ℝ} (h : Lift F 2 q l)
    (ht : Tendsto Y F (𝓝 0)) (hp : ∀ᶠ i in F, 0 < Y i) :
    ∃ d, Tendsto (fun i => (q i (Y i)-q i 0)/Y i) F (𝓝 d) := by
  obtain ⟨d,hd⟩ := h.slope
  refine ⟨d,?_⟩
  intro U hU
  have hh : ∀ᶠ x in F ×ˢ 𝓝 (0:ℝ), deriv (q x.1) x.2 ∈ U := hd.limit.eventually hU
  obtain ⟨_,h₁,_,h₂,he⟩ := eventually_prod_iff.mp (h.diff.and hh)
  obtain ⟨ε,hε,hv⟩ := (nhds_basis_Icc_pos (0:ℝ)).eventually_iff.mp h₂
  change ∀ᶠ i in F, (q i (Y i)-q i 0)/Y i ∈ U
  filter_upwards [h₁,hp,ht.eventually (gt_mem_nhds hε)] with i hi hp' ht'
  have hu (t : ℝ) (hx : t ∈ Icc 0 (Y i)) :=
    he hi (hv (show t ∈ Icc (0-ε) (0+ε) from ⟨by linarith [hx.1],by linarith [hx.2]⟩))
  obtain ⟨t,ht'',he'⟩ := exists_hasDerivAt_eq_slope (q i) (deriv (q i)) hp'
    (fun t h => (hu t h).1.continuousAt.continuousWithinAt)
    (fun t h => (hu t (Ioo_subset_Icc_self h)).1)
  rw [_root_.sub_zero] at he'
  exact he' ▸ (hu t (Ioo_subset_Icc_self ht'')).2

def transient (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :=
  g.powZ (revZ z)*g.unit (revZ z)*f.reduced z - f.powZ z*f.unit z*g.reduced (revZ z)
    + scaleD c z * (W f g z-W f g (atTime z 0)) * g.reduced (revZ z)*f.reduced z

lemma transient_identity (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :
    numerator f g z = transient f g z +
      scaleD c z*gapZ f g z*(g.reduced (revZ z)*f.reduced z) := by
  rw [numerator,transient,W_at];ring

lemma Shot.current_c (hd : p.δ = 0) (hk : p.k = -1) (j : Shot w c v p.a J) :
    ContDiffAt ℝ 8 j.reduced (0,p,0) := by
  have hy : ContDiffAt ℝ 8 j.Y (0,p,0) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (base_zoom hd hk j.L_c))
  have he : j.Y (0,p,0) = (0,p,pos (-p.a)) := by rw [Y,zoom0 hd hk,j.L₀]
  have hc := Shot.P_c hd hk j
  rw [← he] at hc
  exact hc.comp _ hy

lemma transient_c (hd : p.δ = 0) (hk : p.k = -1) (j : Shot w c v p.a J)
    (k : Shot w c v (-p.a) J) : ContDiffAt ℝ 6 (transient j k) (0,p,0) := by
  let z : Zoom := (0,p,0)
  have hg : p.flip.δ = 0 := by simp [hd]
  have h₁ := (Shot.current_c hd hk j).of_le (by norm_num : (6:ℕ∞ω) ≤ 8)
  have h₂ := ((Shot.current_c (p := p.flip) hg hk k).of_le
    (by norm_num : (6:ℕ∞ω) ≤ 8)).comp z (f := revZ) revZ_c.contDiffAt
  have h₃ := (Shot.powZ_c hd hk j).of_le (by norm_num : (6:ℕ∞ω) ≤ 8)
  have h₄ := ((Shot.powZ_c (p := p.flip) hg hk k).of_le
    (by norm_num : (6:ℕ∞ω) ≤ 8)).comp z (f := revZ) revZ_c.contDiffAt
  have h₅ := (Shot.unit_c hd hk j).of_le (by norm_num : (6:ℕ∞ω) ≤ 7)
  have h₆ := ((Shot.unit_c (p := p.flip) hg hk k).of_le
    (by norm_num : (6:ℕ∞ω) ≤ 7)).comp z (f := revZ) revZ_c.contDiffAt
  have hw := W_c hd hk j k
  have ht : ContDiffAt ℝ 6 (fun z => atTime z 0) z := by unfold atTime;fun_prop
  have h₇ := hw.sub (hw.comp z (f := fun z => atTime z 0) ht)
  exact (((h₄.mul h₆).mul h₁).sub ((h₃.mul h₅).mul h₂)).add
    ((((scaleD_c c).contDiffAt.mul h₇).mul h₂).mul h₁)

lemma Match.transient_zero (h : Match f g) (ha : a = 0) (hz : revZ z = z) :
    transient f g z = 0 := by
  have hh : revZ (atTime z 0) = atTime z 0 := congrArg (fun z => atTime z 0) hz
  have hp : f.reduced z = g.reduced z := by rw [Shot.reduced,Shot.reduced,Shot.Y,Shot.Y,h.L_eq ha]
  rw [transient,(h.equal ha hz).1,(h.equal ha hh).1,hz,hp,h.pow_eq ha,h.unit_eq ha]
  ring

lemma Shot.power_vanish (f : Shot w c v a J) (z : Zoom)
    (hp : 0 < exponent f z) : f.powZ (atTime z 0) = 0 := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast f.power
  change (max (0:ℝ) 0)^((J:ℝ)*exponent f z) = 0
  rw [max_self,Real.zero_rpow (mul_pos hj hp).ne']

lemma Ratios.transient_ratio [NeBot F] (s : Ratios F Z ρ p j r) (h : Match i₀ i₁)
    (ht : ∀ᶠ i in F, 0 < (Z i).2.2) :
    ∃ d, Tendsto (fun i => transient i₀ i₁ (Z i)/ρ i/(Z i).2.2) F (𝓝 d) := by
  obtain ⟨q,⟨_,hq⟩,he⟩ := s.divide (transient_c s.drift s.force i₀ i₁)
    (fun ha _ hz => h.transient_zero ha hz)
  obtain ⟨⟨_,hP,hp⟩,_,hQ,hu⟩ := s.powers_positive i₀ i₁
  obtain ⟨d,hd⟩ := lift_quotient hq s.lim.snd_nhds.snd_nhds ht
  refine ⟨d,hd.congr' ?_⟩
  filter_upwards [hp.eventually (lt_mem_nhds hP),hu.eventually (lt_mem_nhds hQ),he,s.positive]
    with i h₁ h₂ h₃ h₄
  have hh : transient i₀ i₁ (atTime (Z i) 0) = 0 := by
    rw [transient,show revZ (atTime (Z i) 0) = atTime (revZ (Z i)) 0 from rfl,
      i₀.power_vanish _ h₂,i₁.power_vanish _ h₁]
    rw [show atTime (atTime (Z i) 0) 0 = atTime (Z i) 0 from rfl]
    ring
  have hz := (mul_eq_zero.mp ((h₃ 0).symm.trans hh)).resolve_left h₄.ne'
  have hc : transient i₀ i₁ (Z i) = ρ i*q i (Z i).2.2 := h₃ _
  rw [hc,hz,_root_.sub_zero,mul_div_cancel_left₀ _ h₄.ne']

end CrossZero.UpperArc.Peak
