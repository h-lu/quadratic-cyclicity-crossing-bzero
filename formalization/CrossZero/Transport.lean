module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import CrossZero.SmoothHit

@[expose] public section

/-! Infinitesimal transport for open segments. This is the open-arc
analogue of the determinant calculation for the Floquet multiplier in
Reuse.Poincare. The end time is allowed to vary. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

namespace QuadFlow
variable {X : QuadField} {z : Plane} {u : ℝ → Plane} {a b T : ℝ}
    (Φ : QuadFlow a b X z u)

def transport (T : ℝ) : Plane →L[ℝ] Plane := fderiv ℝ (fun v => Φ.flow (X,v) T) z

lemma transport_deriv (h : T ∈ Ioo a b) :
    HasFDerivAt (fun v => Φ.flow (X,v) T) (Φ.transport T) z := by
  have hc := (Φ.flow_joint_contDiffAt T h).differentiableAt (by simp)
  exact (hc.comp (f := fun v => (T,X,v)) z (by fun_prop)).hasFDerivAt

lemma tangent (ha : a < 0) (hT : 0 < T) (hb : T < b) :
    Φ.transport T (X.eval z) = X.eval (Φ.flow (X,z) T) := by
  let γ := Φ.flow (X,z)
  have h0 : γ 0 = z := Φ.flow_zero.self_of_nhds
  have hd : ∀ t ∈ Ioo a b, HasDerivAt γ (X.eval (γ t)) t :=
    Φ.flow_hasDerivAt.self_of_nhds
  have h₀ := hd 0 ⟨ha,hT.trans hb⟩
  rw [h0] at h₀
  have ht : T ∈ Ioo a b := ⟨ha.trans hT,hb⟩
  have hh : HasDerivAt (fun s => Φ.flow (X,γ s) T) (Φ.transport T (X.eval z)) 0 :=
    (show HasFDerivAt (fun v => Φ.flow (X,v) T) (Φ.transport T) (γ 0) by
      rw [h0]; exact Φ.transport_deriv ht).comp_hasDerivAt 0 h₀
  have hγ : Tendsto (fun s => (X,γ s)) (𝓝 0) (𝓝 (X,z)) := by
    simpa only [h0] using (tendsto_const_nhds (x := X)).prodMk_nhds h₀.continuousAt.tendsto
  have hs : (fun s => Φ.flow (X,γ s) T) =ᶠ[𝓝 0] (fun s => γ (T+s)) := by
    filter_upwards [hγ.eventually Φ.flow_zero,hγ.eventually Φ.flow_hasDerivAt,
      Ioo_mem_nhds ha (sub_pos.mpr hb)] with s hz hs hs'
    refine quadField_ode_unique (X := X) (γ₁ := Φ.flow (X,γ s)) (γ₂ := fun t => γ (t+s))
      isPreconnected_Icc (left_mem_Icc.mpr hT.le) ?_ ?_ ?_ _ (right_mem_Icc.mpr hT.le)
    · exact fun t h => (hs t ⟨ha.trans_le h.1,h.2.trans_lt hb⟩).hasDerivWithinAt
    · intro t h
      have hi : t+s ∈ Ioo a b := ⟨by linarith [h.1,hs'.1],by linarith [h.2,hs'.2]⟩
      exact ((hd _ hi).comp_add_const t s).hasDerivWithinAt
    · simpa using hz
  exact (hh.congr_of_eventuallyEq hs.symm).unique
    (HasDerivAt.comp_const_add T 0 (by simpa only [add_zero] using hd T ht :
      HasDerivAt γ (X.eval (γ T)) (T+0)))

lemma moving_deriv {x : ℝ → Plane} {τ : ℝ → ℝ} {x' : Plane} {s τ' : ℝ}
    (hx : x s = z) (ht : τ s = T) (hT : T ∈ Ioo a b)
    (hdx : HasDerivAt x x' s) (hdt : HasDerivAt τ τ' s) :
    HasDerivAt (fun r => Φ.flow (X,x r) (τ r))
      (Φ.transport T x' + τ' • X.eval (Φ.flow (X,z) T)) s := by
  let F : Plane × ℝ → Plane := fun p => Φ.flow (X,p.1) p.2
  have hf : DifferentiableAt ℝ F (z,T) :=
    ((Φ.flow_joint_contDiffAt T hT).differentiableAt (by simp)).comp
      (f := fun p : Plane × ℝ => (p.2,X,p.1)) (z,T) (by fun_prop)
  have hinl : HasFDerivAt (fun v : Plane => (v,T)) (ContinuousLinearMap.inl ℝ Plane ℝ) z :=
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const T z)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => by simp)
  have hinr : HasFDerivAt (fun t : ℝ => (z,t)) (ContinuousLinearMap.inr ℝ Plane ℝ) T :=
    ((hasFDerivAt_const z T).prodMk (hasFDerivAt_id T)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => by simp)
  have hx' : fderiv ℝ F (z,T) ∘L ContinuousLinearMap.inl ℝ Plane ℝ = Φ.transport T :=
    (hf.hasFDerivAt.comp z hinl).fderiv.symm
  have ht' : (fderiv ℝ F (z,T) ∘L ContinuousLinearMap.inr ℝ Plane ℝ) 1 =
      X.eval (Φ.flow (X,z) T) := ((hf.hasFDerivAt.comp T hinr).hasDerivAt).unique
    (Φ.flow_hasDerivAt.self_of_nhds T hT)
  have he : HasFDerivAt F (fderiv ℝ F (z,T)) (x s,τ s) := by rw [hx,ht]; exact hf.hasFDerivAt
  have hs : (x',τ') = ContinuousLinearMap.inl ℝ Plane ℝ x' +
      τ' • ContinuousLinearMap.inr ℝ Plane ℝ 1 := by ext <;> simp
  refine (he.comp_hasDerivAt s (hdx.prodMk hdt)).congr_deriv ?_
  rw [hs,map_add,map_smul,← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,
    hx',ht']

end QuadFlow
end CrossZero
