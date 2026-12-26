module

public import CrossZero.CuspUnique

@[expose] public section

/-! Continuation through the positive half of the three-cycle sector.
One coordinate at a time varies through a genuine open interval. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Mixed UpperArc Realization Metric
variable {x y : Space} {ε M r : ℝ}

variable {B k α h : ℝ}

def Sector (r B k α : ℝ) := |B| < r ∧ |k| < r ∧ α ∈ Ioo 0 r ∧ bound B k α = 3

lemma sector_iff : Sector r B k α ↔ ‖(B,k,α)‖ < r ∧ Positive (B,k,α) := by
  simp only [Sector,Positive,Prod.norm_def,Real.norm_eq_abs,max_lt_iff,mem_Ioo]
  constructor
  · rintro ⟨hb,hk,⟨ha,ha'⟩,hn⟩
    exact ⟨⟨hb,hk,by rwa [abs_of_pos ha]⟩,ha,hn⟩
  rintro ⟨⟨hb,hk,ha'⟩,ha,hn⟩
  exact ⟨hb,hk,⟨ha,(le_abs_self _).trans_lt ha'⟩,hn⟩

lemma sector_neg (hr : r < 1/4) (hk : k ∈ Ioo (-r) 0) (ha : α ∈ Ioo 0 r) :
    Sector r 0 k α := by
  have h₀ : Bstar k < 0 := Bstar_neg (by linarith [hk.1]) hk.2
  refine ⟨by rw [abs_zero]; exact ha.1.trans ha.2,?_,ha,?_⟩
  · rw [abs_of_neg hk.2]
    linarith [hk.1]
  rw [bound,ite_eq_left ⟨ha.1.ne',hk.2,h₀⟩]

/-- Continuation of an arbitrary locally constant predicate along a section. -/
lemma along {A : Space → Prop} (hf : ∀ x, ‖x‖ < r → Positive x →
    ∀ᶠ y in 𝓝 x, ‖y‖ < r → Positive y → (A x ↔ A y))
    (f : ℝ → Space) (hc : Continuous f) {u v a b : ℝ}
    (h : ∀ t ∈ Ioo u v, ‖f t‖ < r ∧ Positive (f t))
    (ha : a ∈ Ioo u v) (hb : b ∈ Ioo u v) : A (f a) ↔ A (f b) := by
  refine isPreconnected_Ioo.induction₂ (fun s t => A (f s) ↔ A (f t)) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h' => h'.symm) ha hb
  intro t ht
  have he := (hc.tendsto t).eventually (hf _ (h t ht).1 (h t ht).2)
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with z hz he'
  exact he' (h z hz).1 (h z hz).2

lemma propagate {A : Space → Prop} (hr : r < 1/4) (hh : h ∈ Ioo 0 r)
    (hf : ∀ x, ‖x‖ < r → Positive x → ∀ᶠ y in 𝓝 x, ‖y‖ < r → Positive y → (A x ↔ A y))
    (h₀ : A (anchor h)) (hs : Sector r B k α) : A (B,k,α) := by
  have hr₀ := hh.1.trans hh.2
  have ht : -h^2 ∈ Ioo (-r) 0 := by
    have ht' : h^2 < h := by nlinarith [hh.1,hh.2]
    exact ⟨neg_lt_neg (ht'.trans hh.2),neg_lt_zero.mpr (sq_pos_of_pos hh.1)⟩
  obtain ⟨hb,hk,ha,hn⟩ := hs
  have h₁ : A (0,-h^2,α) := (along hf (fun t => (0,-h^2,t)) (by fun_prop)
    (fun _ hs => sector_iff.mp (sector_neg hr ht hs)) hh ha).mp h₀
  have h₂ (s : ℝ) (hs : s ∈ Ioo (-r) 0) : A (0,s,α) :=
    (along hf (fun t => (0,t,α)) (by fun_prop)
      (fun _ hy => sector_iff.mp (sector_neg hr hy ha)) ht hs).mp h₁
  have h₃ (s : ℝ) (hs : s ∈ Ioo (-r) 0) (hg : Bstar s < B) : A (B,s,α) := by
    have hleft : 0 ∈ Ioo (max (-r) (Bstar s)) r :=
      ⟨max_lt (neg_lt_zero.mpr hr₀) (Bstar_neg (by linarith [hs.1]) hs.2),hr₀⟩
    have hright : B ∈ Ioo (max (-r) (Bstar s)) r :=
      ⟨max_lt (abs_lt.mp hb).1 hg,(abs_lt.mp hb).2⟩
    refine (along hf (fun t => (t,s,α)) (by fun_prop) ?_ hleft hright).mp (h₂ _ hs)
    intro t hy
    have hu := max_lt_iff.mp hy.1
    exact sector_iff.mp ⟨abs_lt.mpr ⟨hu.1,hy.2⟩,(sector_neg hr hs ha).2.1,ha,
      by rw [bound,ite_eq_left ⟨ha.1.ne',hs.2,hu.2⟩]⟩
  unfold bound at hn
  split at hn
  next hx => exact h₃ k ⟨(abs_lt.mp hk).1,hx.2.1⟩ hx.2.2
  split at hn
  next hx =>
    obtain ⟨_,hb',hk',hg⟩ := hx
    have hleft : -h^2 ∈ Ioo (-r) (min r (kInf B α)) :=
      ⟨ht.1,ht.2.trans (lt_min hr₀ (hk'.trans_lt hg))⟩
    have hright : k ∈ Ioo (-r) (min r (kInf B α)) :=
      ⟨(abs_lt.mp hk).1,lt_min (abs_lt.mp hk).2 hg⟩
    have h₄ : A (B,-h^2,α) := h₃ _ ht
      ((Bstar_neg (by linarith [ht.1]) ht.2).trans hb')
    refine (along hf (fun t => (B,t,α)) (by fun_prop) ?_ hleft hright).mp h₄
    intro t hy
    have hu := lt_min_iff.mp hy.2
    refine sector_iff.mp ⟨hb,abs_lt.mpr ⟨hy.1,hu.1⟩,ha,?_⟩
    rcases lt_or_ge t 0 with ht'|ht'
    · rw [bound,ite_eq_left ⟨ha.1.ne',ht',(Bstar_neg (by linarith [hy.1]) ht').trans hb'⟩]
    rw [bound,ite_eq_right (fun h => h.2.1.not_ge ht'),ite_eq_left ⟨ha.1.ne',hb',ht',hu.2⟩]
  split_ifs at hn <;> contradiction

end CrossZero.Cusp
