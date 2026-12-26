module

public import CrossZero.FiniteCritical

@[expose] public section

/-! Classification of the non-ordinary bounded case. Simultaneous
loss of positivity can occur only at two simple endpoint roots. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {v c a k T M : ℝ} {p : Settings}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)}
  {ι : Type*} {F : Filter ι} [NeBot F] {z : ι → Zoom}

def Touch (p : Settings) (T : ℝ) :=
  p.b = foot p.a p.k T - foot (-p.a) p.k T ∧
  p.g = -(foot (-p.a) p.k T)*foot p.a p.k T

lemma Touch.below (h : Touch p T) (hr : Regular p.k T) : p.g < p.k := by
  have hh : 0 < p.k+foot (-p.a) p.k T*foot p.a p.k T := product_pos p.a p.k hr.E_pos
  rw [h.2]
  linarith

lemma Touch.left (h : Touch p T) (t : ℝ) :
    quadratic p t = (t-foot p.a p.k T)*(t+foot (-p.a) p.k T) := by
  rw [quadratic,h.1,h.2]
  ring

lemma Touch.right (h : Touch p T) (t : ℝ) :
    quadratic p.flip t = (t-foot (-p.a) p.k T)*(t+foot p.a p.k T) := by
  rw [quadratic,Settings.flip_b,Settings.flip_g,h.1,h.2]
  ring

lemma two_stops {l r y z : ℝ} (hl : 0 < l) (hr : 0 < r) (hy : l ≤ y) (hz : r ≤ z)
    (hp : quadratic p y = 0) (hq : quadratic p.flip z = 0)
    (hl' : 0 ≤ quadratic p l) (hr' : 0 ≤ quadratic p.flip r) :
    p.b = l-r ∧ p.g = -r*l := by
  have hn := hl.trans_le hy
  have hm := hr.trans_le hz
  simp only [quadratic,Settings.flip_b,Settings.flip_g] at hp hq hl' hr'
  have hb : p.b = y-z := by
    apply mul_left_cancel₀ (add_pos hn hm).ne'
    linear_combination hq-hp
  have hg : p.g = -z*y := by rw [hb] at hp;linarith
  rw [hb,hg] at hl' hr'
  have he : y ≤ l := sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (show 0 ≤ (l-y)*(l+z) by linarith) (add_pos hl hm))
  have hf : z ≤ r := sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (show 0 ≤ (r-z)*(r+y) by linarith) (add_pos hr hn))
  rw [← he.antisymm hy,← hf.antisymm hz]
  exact ⟨hb,hg⟩

lemma strict_or_stop {y : ℝ} (hy : 0 < y) (hp : ∀ t ≥ y, 0 ≤ quadratic p t) :
    Ordinary p y ∨ ∃ t ≥ y, quadratic p t = 0 := by
  rw [ordinary_iff]
  by_cases h : ∀ t ≥ y, 0 < quadratic p t
  · exact Or.inl ⟨hy,h⟩
  push Not at h
  obtain ⟨t,ht,hq⟩ := h
  exact Or.inr ⟨t,ht,hq.antisymm (hp t ht)⟩

lemma atTop_not_zero {D : ι → ℝ} (ht : Tendsto D F atTop) (hz : ∀ᶠ i in F, D i = 0) : False := by
  obtain ⟨i,h,h'⟩ := ((ht.eventually (eventually_gt_atTop 0)).and hz).exists
  exact h.ne' h'

lemma atBot_not_zero {D : ι → ℝ} (ht : Tendsto D F atBot) (hz : ∀ᶠ i in F, D i = 0) : False := by
  obtain ⟨i,h,h'⟩ := ((ht.eventually (eventually_lt_atBot 0)).and hz).exists
  exact h.ne h'

theorem bounded_zero_type (hs : b.Slow c) (hM : Fits M p.a p.k)
    (hz : Tendsto z F (𝓝 ((0:ℝ),p,T))) (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T)
    (hv : ∀ᶠ i in F, ValidZ c (z i)) (hm : ∀ᶠ i in F, (z i).2.1.m = 1)
    (hd : p.δ = 0) (h₁ : p.m = 1) (h₀ : ∀ᶠ i in F, testD c (z i) = 0) :
    BothOrd p T ∨ Touch p T := by
  obtain ⟨hl,hr,_⟩ := limit_polynomials hd hz f g hv
  rw [h₁,one_mul] at hl hr
  rcases strict_or_stop (f.entrance.reg.foot_pos _) hl with h|⟨t,ht,hq⟩ <;>
    rcases strict_or_stop (f.entrance.reg.foot_pos _) hr with h'|⟨u,hu,hs'⟩
  · exact Or.inl ⟨⟨h₁,hd,h⟩,h₁,by simp [hd],h'⟩
  · exact (atTop_not_zero (test_right_stop hs hM hz f g hv hm ⟨h₁,hd,h⟩ hu hs') h₀).elim
  · exact (atBot_not_zero (test_left_stop hs hM hz f g hv hm ⟨h₁,by simp [hd],h'⟩ ht hq) h₀).elim
  exact Or.inr (two_stops (f.entrance.reg.foot_pos _) (f.entrance.reg.foot_pos _) ht hu hq hs'
    (hl _ le_rfl) (hr _ le_rfl))

lemma large_zero_type (hs : b.Slow c) (hz : Tendsto z F (𝓝 ((0:ℝ),p,T)))
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T)
    (hv : ∀ᶠ i in F, ValidZ c (z i)) (h₁ : ∀ᶠ i in F, (z i).2.1.g = 1)
    (hd : p.δ = 0) (hm : p.m = 0) (hg : p.g = 1) (h₀ : ∀ᶠ i in F, testD c (z i) = 0) :
    |p.b| < 2 := by
  have hh := (limit_polynomials hd hz f g hv).2.2 hm
  rw [hg] at hh
  have ht := test_critical hs hz f g hv h₁ hd hm hg
  have hn : p.b ≠ -2 := fun he => atTop_not_zero (ht.1 he) h₀
  have hp : p.b ≠ 2 := fun he => atBot_not_zero (ht.2 he) h₀
  rw [abs_lt]
  exact ⟨lt_of_le_of_ne (by nlinarith) hn.symm,lt_of_le_of_ne (by nlinarith) hp⟩

end CrossZero.UpperArc
