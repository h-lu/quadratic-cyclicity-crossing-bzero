module

public import CrossZero.TripleLate

@[expose] public section

/-! An open certificate for a decreasing negative tail. Every
later regular turn is reached on the same interval, as follows
from the high velocity inequality and the two actual passages. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}

variable {x y t : ℝ}

def High (p : Params) (M : ℝ) :=
  64 ≤ M ∧ StrictAntiOn p.revG (Icc 0 (1/4)) ∧ HighOpen p M

lemma high_near (K d : ℝ) (hm : 64 ≤ M) :
    ∀ᶠ p in 𝓝 (0:Params), Pick K d p → High p M := by
  obtain ⟨r,hr⟩ := high K d
  have h : ∀ᶠ p in 𝓝 (0:Params), ∀ x ∈ Icc M r, p.openTurn x := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    exact (Melnikov.Base.open_zero (hm.trans hx.1)).eventually_joint
  filter_upwards [h,hr,Params.eventually_revG] with p hp hi hs he
  refine ⟨hm,hs,fun Q hQ hrQ => ?_⟩
  rcases le_total Q r with h|h
  · exact hp _ ⟨hQ,h⟩
  exact hi he _ h hrQ

lemma High.mono (h : High p M) (hx : M ≤ x) : High p x :=
  ⟨h.1.trans hx,h.2.1,fun _ hy => h.2.2 _ (hx.trans hy)⟩

lemma High.span (h : High p M) (hx : M ≤ x) (hy : p.regular y) :
    ∀ t ∈ Icc x y, p.openTurn t := by
  intro t ht
  have hh := hx.trans ht.1
  have h₀ := (show (4:ℝ) ≤ 64 by norm_num).trans (h.1.trans hh)
  exact h.2.2 _ hh ⟨by linarith,Params.high_negative h.2.1 h₀ ht.2 hy.2⟩

lemma falling_iff (h : p.openTurn Q) : deriv p.f Q < 0 ↔ 0 < p.D 1 Q := by
  rw [(h.f_deriv one_ne_zero).deriv,div_one,mul_neg_iff,or_iff_right
    (fun hh => h.slopes.2.not_gt hh.1),and_iff_right h.slopes.2,sub_pos,Real.one_lt_exp_iff]

lemma Rising.mono (h : Rising p x) (he : x ≤ y) : Rising p y :=
  Eventually.mono h fun _ hi t ht => hi t (he.trans ht)

lemma Rising.falling (h : Rising p x) (hp : High p M) (hx : M ≤ x)
    (hd : 0 < p.D 1 x) (hy : p.regular y) :
    StrictAntiOn p.f (Icc x y) ∧ ∀ t ∈ Icc x y, deriv p.f t < 0 := by
  have ho := hp.span hx hy
  have hm : StrictMonoOn (p.D 1) (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => ((ho t ht).D_smooth 1).here.continuousAt.continuousWithinAt
    exact fun t ht => h.self_of_nhds t (interior_subset ht).1 (ho t (interior_subset ht))
  have hh (t : ℝ) (ht : t ∈ Icc x y) : deriv p.f t < 0 :=
    (falling_iff (ho t ht)).mpr (hd.trans_le (hm.monotoneOn
      (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1))
  exact ⟨strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t ht => (ho t ht).f_smooth.continuousAt.continuousWithinAt)
    (fun t ht => hh t (interior_subset ht)),hh⟩

def Positive (R : ℝ) := {p : Params | ∃ x ≥ R, p.openTurn x ∧ 0 < p.f x}
def Negative (R : ℝ) := {p : Params | ∃ x ≥ R, p.openTurn x ∧ p.f x < 0 ∧
    deriv p.f x < 0 ∧ Rising p x}

theorem alternatives (h : High p M) (hR : M ≤ R) (hl : Late p R) :
    p ∈ Positive R ∪ Negative R := by
  by_cases ht : p ∈ Positive R
  · exact Or.inl ht
  obtain ⟨x,hx,ho,hd,hr⟩ := hl
  have hv : p.f x ≤ 0 := not_lt.mp fun hh => ht ⟨x,hx.le,ho,hh⟩
  obtain ⟨y,hy,ho'⟩ := (eventually_mem_nhdsWithin.and
    (ho.eventually.filter_mono (nhdsWithin_le_nhds (s := Ioi x)))).exists
  have hxy : x < y := hy
  obtain ⟨ha,hb⟩ := hr.falling h (hR.trans hx.le) hd ho'.1
  have he := right_mem_Icc.mpr hxy.le
  exact Or.inr ⟨y,(hx.trans hxy).le,ho',
    (ha (left_mem_Icc.mpr hxy.le) he hxy).trans_le hv,hb _ he,hr.mono hxy.le⟩

end CrossZero.Realization
