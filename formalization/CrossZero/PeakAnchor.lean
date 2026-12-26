module

public import CrossZero.PeakCapacity

@[expose] public section

/-! Fix a foot farther from the origin than either limiting entrance.
Its two actions are ordinary and have a strictly signed difference
even after normalization by a slow parameter tending to zero. -/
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


def Anchor (p : Settings) (y : ℝ) :=
  1 < y ∧ Ordinary p y ∧ Ordinary p.flip y ∧ ∃ e > 0, 1/y = root 0 p.k e

lemma anchor (p : Settings) : ∃ y, Anchor p y := by
  have ha (q : Settings) : ∀ᶠ t in 𝓝 (0:ℝ), 0 < dual q t :=
    (show ContinuousAt (dual q) 0 by unfold dual;fun_prop).eventually
      (lt_mem_nhds (by simp [dual]))
  obtain ⟨d,hd,hh⟩ := (nhds_basis_Icc_pos (0:ℝ)).eventually_iff.mp ((ha p).and (ha p.flip))
  have ht : Tendsto (root 0 p.k) (𝓝[>] 0) (𝓝 0) := by
    simpa only [root_zero] using (root_continuous' 0 p.k).continuousAt.tendsto
      (x := 0) |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨e,⟨he,h₁⟩,he'⟩ := ((ht.eventually ((gt_mem_nhds hd).and (gt_mem_nhds one_pos))).and
    (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin)).exists
  have hp := root_pos 0 p.k he'
  have hy : 1 < 1/root 0 p.k e := (lt_div_iff₀ hp).mpr (by simpa using h₁)
  have hs : ∀ s ∈ Icc (0:ℝ) (1/(1/root 0 p.k e)), 0 < dual p s ∧ 0 < dual p.flip s := by
    rw [one_div_one_div]
    exact fun s hs => hh (show s ∈ Icc (0-d) (0+d) from
      ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  exact ⟨_,hy,⟨one_pos.trans hy,fun s h => (hs s h).1⟩,
    ⟨one_pos.trans hy,fun s h => (hs s h).2⟩,e,he',one_div_one_div _⟩

lemma Anchor.safe (h : Anchor p y) {e : ℝ} (ha : p.a = 0) (he : 1/y = root 0 p.k e) :
    Safe p e := by
  unfold Safe Along
  rw [Settings.flip_a,Settings.flip_k,ha,neg_zero,← he]
  exact ⟨h.2.1.2,h.2.2.1.2⟩

lemma Anchor.law (h : Anchor p y) (hβ : slowP p β = p) :
    ∃ C : ℝ → ℝ, C β < 0 ∧ ContinuousAt C β ∧ ∀ᶠ t in 𝓝 β,
      ordinaryValue ((slowP p t).flip,y) - ordinaryValue (slowP p t,y) = t*C t := by
  obtain ⟨e,he,ht⟩ := h.2.2.2
  have ha : p.a = 0 := (congrArg Settings.a hβ).symm
  have hs := h.safe ha ht
  have hc : Tendsto (slowP p) (𝓝 β) (𝓝 p) := by
    have hh : ContinuousAt (slowP p) β := by unfold slowP;fun_prop
    simpa only [hβ] using hh.tendsto
  have hv := (hs.mass_c he.le).tendsto.comp (hc.prodMk_nhds tendsto_const_nhds)
  refine ⟨fun t => -mass (slowP p t) e,by simp only [hβ];exact neg_neg_of_pos (hs.mass_pos he),?_,?_⟩
  · unfold ContinuousAt
    simp only [hβ]
    exact hv.neg
  obtain ⟨r,hr,hl⟩ := h.2.1.strong
  obtain ⟨s,hs',hr'⟩ := h.2.2.1.strong
  have hf := ((Settings.flip_c (n := 1)).continuous.tendsto p).comp hc
  filter_upwards [(hc.prodMk_nhds tendsto_const_nhds).eventually hl,
    (hf.prodMk_nhds tendsto_const_nhds).eventually hr'] with t h₁ h₂
  have ht' : 1/y = root 0 (slowP p t).k e := ht
  have h' : Anchor (slowP p t) y :=
    ⟨h.1,h₁.ordinary hr,h₂.ordinary hs',e,he,ht'⟩
  have hlaw := (h'.safe rfl ht').D₀_eq he.le
  have ht₁ : (slowP p t).a = 0 := rfl
  have ht₂ : (slowP p t).b = t := rfl
  simp only [D₀,potential,A₀,C₀,Settings.flip_a,Settings.flip_k,ht₁,ht₂,neg_zero,← ht',
    add_zero,zero_mul,_root_.sub_zero,neg_mul] at hlaw
  rw [mul_neg]
  exact hlaw

end CrossZero.UpperArc.Peak
