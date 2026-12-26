module

public import CrossZero.PathCeiling

@[expose] public section

/-! At a fixed cut, the inner interval has open first arrivals and
two units of multiplicity at most. All other regular heights above it
must be represented in the saddle chart. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}
namespace Setup
variable {P : Setup} {A η e : ℝ}
variable {i j m : ℝ}
variable {M : ℝ}

structure Cut (P : Setup) (s M ε r δ g : ℝ) : Prop where
  large : 256 ≤ M
  scale : 0 < r
  smooth : ContDiffAt ℝ 16 P.l.e.E (coord (atPath r 0 g δ)).1
  mark : M < P.height r δ g s
  ceiling : ∀ y, (P.family r δ g).regular y → y < P.height r δ g 0
  start : 0 < (P.family r δ g).f M
  interior : ∀ y ∈ Icc M (P.height r δ g s), (P.family r δ g).openTurn y ∧
    Band 1 ε (P.family r δ g) y
  count : Counts (P.family r δ g) M ε

theorem cuts (P : Setup) (hs : 0 < s) (hs' : s < 1) :
    ∃ M ε : ℝ, 256 ≤ M ∧ Uniform (fun r g δ => P.Cut s M ε r δ g) := by
  let ε := s^P.J/2
  have hε : 0 < ε := half_pos (pow_pos hs _)
  have hε' : ε ≤ 1 := by unfold ε;linarith [pow_lt_one₀ hs.le hs' P.power.ne']
  obtain ⟨M,hM,hc⟩ := counts_near P.pos hε hε'
  have h₁ := P.cap_near M hs hs'
  have h₂ := uniform_finite P.pos M
  have h₃ := uniform_band P.pos hε
  have h₄ := params_near P.c Params.eventually_revG
  refine ⟨M,ε,hM,?_⟩
  unfold Uniform
  filter_upwards [h₁,h₂,h₃,h₄,hc,self_mem_nhdsWithin] with r h₁ h₂ h₃ h₄ hc hr g δ hg hd
  obtain ⟨he,hn,hm,hb⟩ := h₁ g δ hg hd
  have ht := P.height_anti (show 0 < r from hr) le_rfl hs g δ
  have hq : 64 ≤ M := by linarith
  refine ⟨hM,hr,he,hm,?_,(h₂ g δ hg hd M (right_mem_Icc.mpr hq)).2,?_,hc g δ hg hd⟩
  · intro y hy
    by_contra! h
    have hp : 4 ≤ P.height r δ g 0 := by linarith
    exact hn ⟨by linarith,Params.high_negative (h₄ g δ hg hd) hp h hy.2⟩
  intro y hy
  have h₅ := (band (mul_pos P.pos (show 0 < r from hr))
    (by linarith : 0 < P.height r δ g s) hε hb g δ).inward hε' (by linarith [hy.1]) hy.2
  exact ⟨h₃ g δ hg hd y ⟨hq.trans hy.1,h₅⟩,h₅⟩

lemma Cut.outside (h : P.Cut s M ε r δ g) (hs : 0 < s) (hy : (P.family r δ g).regular y)
    (hh : P.height r δ g s < y) :
    ∃ t ∈ Ioo (0:ℝ) s, P.height r δ g t = y :=
  P.height_between hs ⟨hh,h.ceiling _ hy⟩

end Setup
end CrossZero.Transition
