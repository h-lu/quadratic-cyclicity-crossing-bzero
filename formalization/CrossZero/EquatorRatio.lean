module

public import CrossZero.EquatorAngle

@[expose] public section

/-! The normalized limiting ratio extends through reciprocal height
zero with a strictly negative derivative there, also at zero tilt. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Fiber
variable {p : Settings} {c s a u T : ℝ} {z : Plane} {x : Family}
variable {n : ℕ} {K : Set BasePoint} {b : Chart K n} {v M : ℝ}
open Saddle
variable {L R : Family → ℝ}

lemma FaceLaw.values (h : FaceLaw a L) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), s*L (ref a,s) = foot a 1 (1/s) := by
  have ht : Tendsto (fun s : ℝ => (a,s)) (𝓝[>] 0) (𝓝 (a,0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [ht.eventually h,self_mem_nhdsWithin] with s hs hs'
  exact hs hs'

theorem FaceLaw.slope (hl : FaceLaw a L) (hr : FaceLaw (-a) R)
    (hL : ContDiffAt ℝ 2 L (tip a)) (hR : ContDiffAt ℝ 2 R (tip (-a)))
    (hp : 0 < L (tip a)) :
    ∃ S : ℝ → ℝ, S 0 = 1 ∧ (∃ d < 0, HasDerivAt S d 0) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), S s = slopeS a 1 (1/s) := by
  obtain ⟨G,hc,he⟩ := hl.extend hr hL hR
  let l (s : ℝ) := L (ref a,s)
  let r (s : ℝ) := R (ref (-a),s)
  have hd : DifferentiableAt ℝ l 0 :=
    (hL.differentiableAt (by norm_num)).comp 0 (f := fun s => (ref a,s)) (by fun_prop)
  have hd' : DifferentiableAt ℝ r 0 :=
    (hR.differentiableAt (by norm_num)).comp 0 (f := fun s => (ref (-a),s)) (by fun_prop)
  have hg := angular_pos hc hd.continuousAt hd'.continuousAt hp he hl.values hr.values
  let S (s : ℝ) := (1-s*G s)/(1+s*r s*(s*l s))
  refine ⟨S,by simp [S],⟨-G 0,neg_neg_of_pos hg,?_⟩,?_⟩
  · have hi := hasDerivAt_id' (0:ℝ)
    have hn := (hi.mul (hc.differentiableAt (by norm_num)).hasDerivAt).const_sub 1
    have hm := ((hi.mul hd'.hasDerivAt).mul (hi.mul hd.hasDerivAt)).const_add 1
    exact (hn.div hm (by simp)).congr_deriv (by simp)
  filter_upwards [he,hl.values,hr.values] with s hs h₁ h₂
  dsimp only [S,l,r]
  rw [hs,h₁,h₂]
  rfl

lemma Profile.slope {m : ℕ} {b : Chart K (m+1)}
    (f : Profile b c v a) (g : Profile b c v (-a)) :
    ∃ S : ℝ → ℝ, S 0 = 1 ∧ (∃ d < 0, HasDerivAt S d 0) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), S s = slopeS a 1 (1/s) :=
  f.law.slope g.law (f.smooth.of_le (by exact_mod_cast (show 2 ≤ m+1+1 by omega)))
    (g.smooth.of_le (by exact_mod_cast (show 2 ≤ m+1+1 by omega))) f.pos

end CrossZero.UpperArc.Equator
