module

public import CrossZero.LargeComparison

@[expose] public section

/-! Sequential differences in drift, b and a at the symmetric
large-scale base. The centre identity is needed only for strictly
positive r and m. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Far
open Horizontal Defect Fiber
variable {a k β T : ℝ}

abbrev Frame := Plane × Plane
abbrev Data := Three Frame

def ref (a k β T : ℝ) : Data := (((((0,0),(k,T)),a),β),0)
def preset (a k β : ℝ) : Settings := ((0,a),(k,β),(1,0))
def unpack (x : Data) : Zoom :=
  let y := x.1.1.1
  (y.1.1,((y.1.2,x.1.1.2),(y.2.1,x.1.2),(1,x.2)),y.2.2)
def cone (x : Data) := 0 < x.1.1.1.1.1 ∧ 0 < x.1.1.1.1.2

@[simp] lemma unpack_ref (a k β T : ℝ) :
    unpack (ref a k β T) = (0,preset a k β,T) := rfl
@[fun_prop] lemma unpack_c {r : ℕ∞ω} : ContDiff ℝ r unpack := by unfold unpack;fun_prop
lemma preset_far (a k : ℝ) (hb : |β| < 2) : Far (preset a k β) := ⟨rfl,rfl,rfl,hb⟩

def x₀ (x : Data) : Data := (((x.1.1.1,0),0),0)
def bPart (F : Data → ℝ) (x : Data) := divide (fun y => F (y,0)) x.1
def aPart (F : Data → ℝ) (x : Data) := divide (fun y => F ((y,0),0)) x.1.1
def dPart (F : Data → ℝ) (x : Data) := divide F x

lemma split (F : Data → ℝ) (x : Data) (h : F (x₀ x) = 0) :
    F x = x.1.2*bPart F x + x.1.1.2*aPart F x + x.2*dPart F x := by
  unfold bPart aPart dPart
  rw [divide_mul,divide_mul,divide_mul]
  unfold x₀ at h
  rw [h]
  ring

lemma parts_c {F : Data → ℝ} (hc : ContDiffAt ℝ 2 F (ref 0 k β T))
    (h₀ : ContDiffAt ℝ 2 F (ref 0 k 0 T)) :
    ContinuousAt (bPart F) (ref 0 k β T) ∧ ContinuousAt (aPart F) (ref 0 k β T) ∧
    ContinuousAt (dPart F) (ref 0 k β T) := by
  have h₁ : ContDiffAt ℝ 2 (fun y => F (y,0)) (ref 0 k β T).1 :=
    hc.comp _ (f := fun y => (y,0)) (contDiffAt_id.prodMk contDiffAt_const)
  have h₂ : ContDiffAt ℝ 2 (fun y => F (y,0)) (ref 0 k 0 T).1 :=
    h₀.comp _ (f := fun y => (y,0)) (contDiffAt_id.prodMk contDiffAt_const)
  have h₃ : ContDiffAt ℝ 2 (fun y => F ((y,0),0)) (ref 0 k 0 T).1.1 :=
    h₂.comp _ (f := fun y => (y,0)) (contDiffAt_id.prodMk contDiffAt_const)
  exact ⟨(divide_smooth (n := 0) h₁ h₂).continuousAt.comp (f := Prod.fst) continuousAt_fst,
    (divide_smooth_zero (n := 0) h₃).continuousAt.comp (f := fun x : Data => x.1.1) continuousAt_fst.fst,
    (divide_smooth_zero (n := 0) hc).continuousAt⟩

lemma bPart_eq (F : Data → ℝ) (k β T : ℝ) :
    β*bPart F (ref 0 k β T) = F (ref 0 k β T)-F (ref 0 k 0 T) :=
  divide_mul (fun y => F (y,0)) (ref 0 k β T).1

lemma aPart_eq (F : Data → ℝ) (a k T : ℝ) :
    a*aPart F (ref a k 0 T) = F (ref a k 0 T)-F (ref 0 k 0 T) :=
  divide_mul (fun y => F ((y,0),0)) (ref a k 0 T).1.1

lemma aPart_independent (F : Data → ℝ) (k β T : ℝ) :
    aPart F (ref 0 k β T) = aPart F (ref 0 k 0 T) := rfl

lemma ref_c (k T : ℝ) : Continuous (fun q : Plane => ref q.1 k q.2 T) := by
  unfold ref;fun_prop

end CrossZero.UpperArc.Far
