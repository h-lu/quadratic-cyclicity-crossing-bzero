module

public import CrossZero.CriticalPair

@[expose] public section

/-! The linear fast equation at a finite turn. Write
s = -X/(1+K Y). The time-density polynomial of s is
1+a s+K s². The first integral is E(Y) + I(s). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle

variable {a k s t T : ℝ}

def data (a k : ℝ) : Settings := ((1,a),(k,-a),(k,0))
def D (a k s : ℝ) := 1+a*s+k*s^2
def time (a k s : ℝ) := s/D a k s
def I (a k s : ℝ) := ∫ u in (0:ℝ)..s, time a k u
def base (k Y : ℝ) := 1+k*Y
def E (k Y : ℝ) := ∫ t in (0:ℝ)..Y, 1/base k t

def Clear (a k s : ℝ) := 0 ≤ s ∧ ∀ t ∈ Icc (0:ℝ) s, 0 < D a k t
def Regular (k Y : ℝ) := 0 < Y ∧ 0 < base k Y

@[simp] lemma D_zero (a k : ℝ) : D a k 0 = 1 := by simp [D]
@[simp] lemma I_zero (a k : ℝ) : I a k 0 = 0 := by simp [I]
@[simp] lemma E_zero (k : ℝ) : E k 0 = 0 := by simp [E]
@[simp] lemma base_zero (k : ℝ) : base k 0 = 1 := by simp [base]

lemma D_dual (a k : ℝ) : D a k = dual (data a k) := by
  ext t
  simp [D,dual,data,Settings.b,Settings.g]

lemma I_initial (a k : ℝ) : I a k = initial (data a k) := by
  unfold I time initial inverseRate
  rw [D_dual]

lemma Regular.below (h : Regular k T) (ht : t ∈ Icc (0:ℝ) T) : 0 < base k t := by
  rcases le_total 0 k with hk|hk
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk ht.1)
  · exact h.2.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left ht.2 hk) _)

lemma Clear.below (h : Clear a k s) (ht : t ∈ Icc (0:ℝ) s) : Clear a k t :=
  ⟨ht.1,fun u hu => h.2 u (Icc_subset_Icc_right ht.2 hu)⟩

lemma Clear.pos (h : Clear a k s) : 0 < D a k s := h.2 _ (right_mem_Icc.mpr h.1)

lemma D_c (a k : ℝ) : Continuous (D a k) := by unfold D;fun_prop
lemma base_c (k : ℝ) : Continuous (base k) := by unfold base;fun_prop

lemma Clear.time_c (h : Clear a k s) : ContinuousOn (time a k) (Icc 0 s) :=
  continuousOn_id.div (D_c a k).continuousOn (fun u hu => (h.2 u hu).ne')

lemma Clear.I_c (h : Clear a k s) (n : ℕ) :
    ContDiffAt ℝ n (fun x : Plane × ℝ => I x.1.1 x.1.2 x.2) ((a,k),s) := by
  apply primitive_local (g := fun x : Plane × ℝ => time x.1.1 x.1.2 x.2)
  rw [uIcc_of_le h.1]
  intro u hu
  unfold time D
  fun_prop (disch := exact (h.2 u hu).ne')

lemma Regular.E_c (h : Regular k T) (n : ℕ) :
    ContDiffAt ℝ n (fun x : Plane => E x.1 x.2) (k,T) := by
  apply primitive_local (g := fun x : Plane => 1/base x.1 x.2)
  rw [uIcc_of_le h.1.le]
  intro u hu
  unfold base
  fun_prop (disch := exact (h.below hu).ne')

lemma Clear.I_deriv (h : Clear a k s) : HasDerivAt (I a k) (time a k s) s := by
  have ho : IsOpen {t | 0 < D a k t} := isOpen_lt continuous_const (by unfold D;fun_prop)
  have hc : ContinuousOn (time a k) {t | 0 < D a k t} :=
    continuousOn_id.div (D_c a k).continuousOn (fun t ht => (show 0 < D a k t from ht).ne')
  exact intervalIntegral.integral_hasDerivAt_right (h.time_c.intervalIntegrable_of_Icc h.1)
    (hc.stronglyMeasurableAtFilter ho _ h.pos) (hc.continuousAt (ho.mem_nhds h.pos))

lemma Regular.E_deriv (h : Regular k T) : HasDerivAt (E k) (1/base k T) T := by
  have ho : IsOpen {t | 0 < base k t} := isOpen_lt continuous_const (by unfold base;fun_prop)
  have hc : ContinuousOn (fun t => 1/base k t) {t | 0 < base k t} :=
    continuousOn_const.div (base_c k).continuousOn (fun t ht => (show 0 < base k t from ht).ne')
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (show Icc 0 T ⊆ _ from fun _ hu => h.below hu)).intervalIntegrable_of_Icc h.1.le)
    (hc.stronglyMeasurableAtFilter ho _ h.2) (hc.continuousAt (ho.mem_nhds h.2))

lemma Regular.E_pos (h : Regular k T) : 0 < E k T := by
  have hc : ContinuousOn (fun t => 1/base k t) (Icc 0 T) :=
    continuousOn_const.div (base_c k).continuousOn (fun t ht => (h.below ht).ne')
  exact intervalIntegral.integral_pos h.1 hc (fun t ht =>
    (one_div_pos.mpr (h.below (Ioc_subset_Icc_self ht))).le)
    ⟨T,right_mem_Icc.mpr h.1.le,one_div_pos.mpr h.2⟩

end CrossZero.UpperArc
