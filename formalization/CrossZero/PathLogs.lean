module

public import CrossZero.PathLive

@[expose] public section

/-! The action gap suppresses the left tail. The exact logarithmic
identities can be differentiated at fixed r,t for every r>0. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}

lemma ratio_bound {A B D L R : ℝ} (ha : 0 < A) (hb : 0 < B) (hd : 0 < D) (hε : 0 < ε)
    (he : -D*Real.log A - -D*Real.log B = L-R) (h : 0 < L-R+D*Real.log ε) :
    A < ε*B := by
  apply (Real.log_lt_log_iff ha (mul_pos hε hb)).mp
  rw [Real.log_mul hε.ne' hb.ne']
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith

lemma log_deriv {L T : Arg → ℝ} (hT : 0 < T z) (h₁ : ContDiffAt ℝ 8 T z)
    (h₂ : ContDiffAt ℝ 8 L z) (D C : ℝ)
    (he : ∀ᶠ g in 𝓝 z.2, -D*Real.log (T (z.1,g)) = L (z.1,g)+C) :
    D*lastD T z = -lastD L z*T z := by
  have h₃ := (((lastD_eq (n := 7) h₁).log hT.ne').const_mul (-D)).congr_of_eventuallyEq
    (show (fun g => L (z.1,g)+C) =ᶠ[𝓝 z.2] (fun g => -D*Real.log (T (z.1,g))) from he.mono fun _ h => h.symm)
  have h₄ := h₃.unique ((lastD_eq (n := 7) h₂).add_const C)
  change -D*(lastD T z/T z) = lastD L z at h₄
  field_simp at h₄
  linarith

namespace Setup
variable (P : Setup)

lemma action_zero : P.AR 0 < P.AL 0 := by
  rw [show (0:Arg) = ((0,0),0) from rfl,P.AL_face,P.AR_face]
  exact action_gap

lemma d_smooth : ContDiff ℝ 8 P.d := by unfold d;fun_prop
@[simp] lemma d_zero : P.d 0 = 0 := by simp [d]

lemma ratio (hε : 0 < ε) : ∀ᶠ z in 𝓝 (0:Arg), 0 < z.1.1 → P.TL z < ε*P.TR z := by
  have he := (P.AL_smooth.continuousAt.sub P.AR_smooth.continuousAt).add
    (P.d_smooth.continuous.continuousAt.mul (continuousAt_const (y := Real.log ε)))
  have hh : 0 < P.AL 0-P.AR 0+P.d 0*Real.log ε := by simpa using P.action_zero
  filter_upwards [he.eventually (lt_mem_nhds hh),P.logs] with z hz h hr
  apply ratio_bound (h hr).tl (h hr).tr (P.d_pos hr) hε _ hz
  rw [(h hr).left,(h hr).right]
  ring

lemma slopes : ∀ᶠ z in 𝓝 (0:Arg), 0 < z.1.1 →
    P.d z * lastD P.TL z = -lastD P.AL z * P.TL z ∧
    P.d z * lastD P.TR z = -lastD P.AR z * P.TR z := by
  filter_upwards [P.TL_smooth.eventually (by simp),P.TR_smooth.eventually (by simp),
    P.AL_smooth.eventually (by simp),P.AR_smooth.eventually (by simp),
    eventually_eventually_nhds.mpr P.logs] with z hl hr ha hb he hm
  have ht : Tendsto (fun g => (z.1,g)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h := he.self_of_nhds hm
  exact ⟨log_deriv h.tl hl ha _ (commonLog P.c z.1.1)
    ((ht.eventually he).mono fun _ hg => (hg hm).left),
    log_deriv h.tr hr hb _ (commonLog P.c z.1.1)
    ((ht.eventually he).mono fun _ hg => (hg hm).right)⟩

end Setup
end CrossZero.Transition
