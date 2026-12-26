module

public import CrossZero.PeakAnchor

@[expose] public section

/-! The anchoring difference is an inequality on the actual first
passes, with the common logarithms cancelled before dividing. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

variable {β : ℝ} {Y R : ι → ℝ} {y : ℝ}


lemma Shot.finite_data (j : Shot w c v p.a J) (hM : Fits M p.a (-1))
    (hd : p.δ = 0) (hk : p.k = -1) (hm : p.m = 1) (ho : Ordinary p y) :
    ContDiffAt ℝ 2 (w.finiteSlope c (fixedV v)) (0,p,y) ∧
    ∃ C > 0, ∀ᶠ z in 𝓝 ((0:ℝ),p,y), 0 < z.1 → z.2.1.m = 1 →
      |w.costSlope c v z - (w.finiteSlope c (fixedV v) z + commonSlope c z.1)| ≤ C*|z.2.1.δ| := by
  have he : Exit b c (atLimit p.a p.k) := by rw [hk];exact j.exit
  have hn : 0 < w.normValue c (atLimit p.a p.k) := by rw [hk];exact j.norm
  have hv : ∀ᶠ q in 𝓝 (atLimit p.a p.k), 0 < q.m → w.Valid c q j.ε := by rw [hk];exact j.valid
  obtain ⟨C,hC,h⟩ := w.ordinary_near (Nat.succ_pos _) (Nat.succ_pos _)
    hM.1 (by rw [hk];exact hM.2.1) hd ho he hn hv j.level
  exact ⟨(w.finite_smooth (Nat.succ_pos _) (Nat.succ_pos _) hm hd ho he hn (V := fixedV v)
    j.level.1 contDiffAt_const).2.of_le (by norm_num),C,hC,
      h.mono fun _ hx h₁ h₂ => (hx h₁ h₂).slope⟩

namespace Dominant
variable [NeBot F] (s : Dominant F Z ρ p β)
include s

lemma anchor_limit (i₀ : Shot w c v p.a J) (i₁ : Shot w c v (-p.a) J)
    (hM : Fits M p.a (-1)) (hm : p.m = 1)
    (hv : ∀ᶠ i in F, 0 < (Z i).1 ∧ (Z i).2.1.m = 1) (ho : Anchor p y)
    (hY : Tendsto Y F (𝓝 y)) (hR : Tendsto (fun i => (R i-Y i)/ρ i) F (𝓝 0)) :
    ∃ d < 0, Tendsto (fun i => (w.costSlope c v (atTime (revZ (Z i)) (R i)) -
      w.costSlope c v (atTime (Z i) (Y i)))/ρ i) F (𝓝 d) := by
  obtain ⟨C,hC,hc,hf⟩ := ho.law s.slowP_eq
  obtain ⟨h₁,A,_,ha⟩ := i₀.finite_data hM s.drift s.force hm ho.2.1
  obtain ⟨h₂,B,_,hb⟩ := Shot.finite_data (p := p.flip) i₁ hM.neg
    (by simp [s.drift]) s.force hm ho.2.2.1
  have h₃ := s.translate hY hR h₁ h₂ hc (hf.mono fun t ht => by
    rw [w.finiteSlope_zero,w.finiteSlope_zero];exact ht)
  have h₄ : Tendsto R F (𝓝 y) := by
    have hh := hY.add (hR.mul s.scale)
    rw [zero_mul,add_zero] at hh
    apply hh.congr'
    filter_upwards [s.positive] with i hi
    rw [div_mul_cancel₀ _ hi.ne',add_sub_cancel]
  have hl : Tendsto (fun i => atTime (Z i) (Y i)) F (𝓝 (0,p,y)) :=
    s.lim.fst_nhds.prodMk_nhds (s.lim.snd_nhds.fst_nhds.prodMk_nhds hY)
  have hr : Tendsto (fun i => atTime (revZ (Z i)) (R i)) F (𝓝 (0,p.flip,y)) := by
    have ht := (revZ_c (s := 1)).continuous.continuousAt.tendsto.comp s.lim
    exact ht.fst_nhds.prodMk_nhds (ht.snd_nhds.fst_nhds.prodMk_nhds h₄)
  have h₅ := s.small.abs.const_mul (A+B)
  rw [abs_zero,mul_zero] at h₅
  refine ⟨_,hC,tendsto_error h₃ h₅ ?_⟩
  filter_upwards [hl.eventually ha,hr.eventually hb,hv,s.positive] with i hi hj hv' hp
  have hl' := hi hv'.1 hv'.2
  have hr' := hj hv'.1 hv'.2
  let a := atTime (Z i) (Y i)
  let b := atTime (revZ (Z i)) (R i)
  let q := commonSlope c (Z i).1
  let S := w.costSlope c v
  let T := w.finiteSlope c (fixedV v)
  change |S b-(T b+q)| ≤ B*|-(Z i).2.1.δ| at hr'
  change |S a-(T a+q)| ≤ A*|(Z i).2.1.δ| at hl'
  rw [abs_neg] at hr'
  change |(S b-S a)/ρ i-(T b-T a)/ρ i| ≤ _
  rw [← sub_div,abs_div,abs_div,← mul_div_assoc,add_mul,
    show S b-S a-(T b-T a) = S b-(T b+q)-(S a-(T a+q)) by ring]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    ((add_le_add hr' hl').trans_eq (add_comm ..))) (abs_nonneg _)

end Dominant
end CrossZero.UpperArc.Peak
