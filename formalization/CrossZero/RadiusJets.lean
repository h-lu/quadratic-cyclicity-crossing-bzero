module

public import CrossZero.RadiusExact

@[expose] public section

/-! Cubic trial solutions.  The certificates below are polynomial
identities for the full residual in all seven equations. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

def fixedJet (d : ℝ) : Space :=
  (d,(2*d^3+d^2,d^2-1,d-3*d^3,d^2+1,1),d-2*d^2)

def freeJet (d : ℝ) : Space :=
  (d/2+3*d^3/8,(d^2/4+d^3/4,d^2/4-1,d/2,d^2/4+1,1),d/2-d^2/2+3*d^3/8)

def fixedError (d : ℝ) : Space :=
  (0,
   (-24*d^3-12*d^2+14*d+7,
    6*d^3-7*d^2+2*d+4,
    -12*d^5+6*d^4-4*d^3+24*d^2-3*d-2,
    36*d^6-18*d^5+12*d^4-23*d^2+2*d+8,
    -42*d^5-27*d^4+24*d^3+16*d^2-6*d-1),
   9*d^6-12*d^4-33*d^3-13*d^2+7*d+4)

def freeError (d : ℝ) : Space :=
  (-63*d^6/512+3*d^5/128-9*d^4/32-17*d^3/128-d^2/32-17*d/32+1/2,
   (-27*d^6/256+9*d^5/64-27*d^4/64+3*d^3/32-3*d^2/16-d/2+1/16,
    27*d^7/1024-9*d^6/256+15*d^4/128-3*d^3/8+17*d^2/64-5*d/16-1/8,
    -27*d^8/512+9*d^7/512-9*d^6/64-21*d^5/128-9*d^4/128-37*d^3/128-15*d^2/32+3*d/16-7/8,
    -3*d^3/64+7*d^2/64-5*d/16+1/8,
    -63*d^6/1024+3*d^5/256-33*d^4/256-3*d^3/32+d^2/64-3*d/16-1/16),
   63*d^6/1024+9*d^5/128+15*d^4/64+45*d^3/128+23*d^2/64+d/2+1/4)

lemma fixedJet_tendsto : Tendsto fixedJet (𝓝 0) (𝓝 seed) := by
  have hc : Continuous fixedJet := by unfold fixedJet; fun_prop
  simpa [fixedJet,seed,z₀] using hc.tendsto 0
lemma freeJet_tendsto : Tendsto freeJet (𝓝 0) (𝓝 seed) := by
  have hc : Continuous freeJet := by unfold freeJet; fun_prop
  simpa [freeJet,seed,z₀] using hc.tendsto 0
lemma fixedError_cont : Continuous fixedError := by unfold fixedError; fun_prop
lemma freeError_cont : Continuous freeError := by unfold freeError; fun_prop

set_option maxHeartbeats 900000 in
lemma fixed_residual (d : ℝ) : system (fixedJet d) - target d = d^4 • fixedError d := by
  ext <;> simp [system,fixedJet,fixedError,target,grad,psi,z₀,Z.p,Z.l,Z.v,Z.r,Z.t] <;> ring

set_option maxHeartbeats 1500000 in
lemma free_residual (d : ℝ) : full (freeJet d) - target d = d^4 • freeError d := by
  ext <;> simp [full,parameter,partialBeta,system,freeJet,freeError,target,grad,psi,z₀,
    Z.p,Z.l,Z.v,Z.r,Z.t] <;> ring

end CrossZero.Radius
