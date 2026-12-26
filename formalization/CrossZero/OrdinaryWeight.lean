module

public import CrossZero.EnergyPositive
public import CrossZero.UpperOrdinary

@[expose] public section

/-! The limiting density and its two primitives on ordinary
intervals. Reciprocal feet keep the integrands continuous at zero. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {e d T : ℝ} {p : Settings}

def BothOrd (p : Settings) (T : ℝ) := OrdinaryAt p T ∧ OrdinaryAt p.flip T
def Along (p : Settings) (e : ℝ) :=
  ∀ s ∈ Icc (0:ℝ) (root p.a p.k e), 0 < dual p s
def Safe (p : Settings) (e : ℝ) := Along p e ∧ Along p.flip e

lemma OrdinaryAt.along (h : OrdinaryAt p T) : Along p (E p.k T) := by
  simpa only [Along,foot,one_div_one_div] using h.2.2.2

lemma BothOrd.safe (h : BothOrd p T) : Safe p (E p.k T) :=
  ⟨h.1.along,h.2.along⟩

lemma Along.below (h : Along p e) (hd : d ≤ e) : Along p d :=
  fun _ hx => h _ (Icc_subset_Icc_right (root_mono _ _ hd) hx)

lemma Along.pos (h : Along p e) : 0 < dual p (root p.a p.k e) :=
  h _ (right_mem_Icc.mpr (root_nonneg _ _ _))

lemma Safe.below (h : Safe p e) (hd : d ≤ e) : Safe p d :=
  ⟨h.1.below hd,h.2.below hd⟩

def leftRoot (x : Foot) := root x.1.a x.1.k x.2
def rightRoot (x : Foot) := root (-x.1.a) x.1.k x.2
def ratioAt (x : Foot) := sNorm x.1.a x.1.k x.2
def denW (x : Foot) := dual x.1.flip (rightRoot x)*dual x.1 (leftRoot x)
def topW (x : Foot) := (rightRoot x+leftRoot x)*(1+x.1.k*rightRoot x*leftRoot x)
def density (p : Settings) (e : ℝ) := topW (p,e)/denW (p,e)
def moment (p : Settings) (e : ℝ) := density p e * ratioAt (p,e)

def mass (p : Settings) (e : ℝ) := ∫ t in (0:ℝ)..e, density p t
def firstMoment (p : Settings) (e : ℝ) := ∫ t in (0:ℝ)..e, moment p t

@[fun_prop] lemma leftRoot_c : Continuous leftRoot :=
  root_continuous.comp (f := fun x : Foot => ((x.1.a,x.1.k),x.2))
    (by unfold Settings.a Settings.k;fun_prop)

@[fun_prop] lemma rightRoot_c : Continuous rightRoot :=
  root_continuous.comp (f := fun x : Foot => ((-x.1.a,x.1.k),x.2))
    (by unfold Settings.a Settings.k;fun_prop)

@[fun_prop] lemma ratioAt_c : Continuous ratioAt :=
  sNorm_continuous.comp (f := fun x : Foot => ((x.1.a,x.1.k),x.2))
    (by unfold Settings.a Settings.k;fun_prop)

@[fun_prop] lemma denW_c : Continuous denW := by
  unfold denW dual
  simp only [Settings.flip_b,Settings.flip_g]
  unfold Settings.b Settings.g
  fun_prop

@[fun_prop] lemma topW_c : Continuous topW := by unfold topW Settings.k;fun_prop

lemma Safe.den (h : Safe p e) : 0 < denW (p,e) := mul_pos h.2.pos h.1.pos

lemma Safe.density_pos (h : Safe p e) (he : 0 < e) : 0 < density p e :=
  div_pos (mul_pos (add_pos (root_pos _ _ he) (root_pos _ _ he)) (roots_pos _ _ he)) h.den

lemma Safe.density_c (h : Safe p e) :
    ContDiffAt ℝ (0:ℕ) (fun x : Foot => density x.1 x.2) (p,e) :=
  ((contDiff_zero.mpr topW_c).contDiffAt.div
    (contDiff_zero.mpr denW_c).contDiffAt h.den.ne')

lemma Safe.moment_c (h : Safe p e) :
    ContDiffAt ℝ (0:ℕ) (fun x : Foot => moment x.1 x.2) (p,e) :=
  h.density_c.mul (contDiff_zero.mpr ratioAt_c).contDiffAt

lemma Safe.mass_c (h : Safe p e) (he : 0 ≤ e) :
    ContinuousAt (fun x : Foot => mass x.1 x.2) (p,e) := by
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := (0:ℕ))
  apply Saddle.primitive_local (g := fun x : Foot => density x.1 x.2)
  rw [uIcc_of_le he]
  exact fun t ht => (h.below ht.2).density_c

lemma Safe.firstMoment_c (h : Safe p e) (he : 0 ≤ e) :
    ContinuousAt (fun x : Foot => firstMoment x.1 x.2) (p,e) := by
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := (0:ℕ))
  apply Saddle.primitive_local (g := fun x : Foot => moment x.1 x.2)
  rw [uIcc_of_le he]
  exact fun t ht => (h.below ht.2).moment_c

end CrossZero.UpperArc
