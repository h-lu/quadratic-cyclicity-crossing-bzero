module

public import CrossZero.NominalCompare

@[expose] public section

/-! The common singular part cancels before the limiting argument.
Only the contribution beyond r/4 can then diverge. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Horizontal
variable {n : ℕ} {K : Set BasePoint} {c l r t y : ℝ} {p : Settings} {b : Chart K n}

lemma Chart.cost_add (hm : 0 < p.m) (hl : 0 < l) (ht : t ∈ Icc l 1)
    (ha : allowed b c p l 1) :
    b.cost c p l 1 = b.cost c p l t+b.cost c p t 1 := by
  have hc : ContinuousOn (b.rate c p) (Icc l 1) :=
    fun u hu => (b.rate_c hm.le (hl.trans_le hu.1) (ha u hu)).continuousWithinAt
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    ((hc.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)).symm

def Chart.adjusted (b : Chart K n) (c : ℝ) (x : Zoom) :=
  b.total c x-largeLog c x.1 x.2.1.m x.2.2

def Chart.rear (b : Chart K n) (c r : ℝ) (p : Settings) :=
  (c*r)^2*b.cost c (p.stretch r) (r*(1/4)) 1

lemma Chart.adjusted_lower (hs : b.Sandwich c r p) (hp : LargePositive (r,p,y))
    (hb : p.b ∈ Icc (0:ℝ) 3) (hy : p.m*y ≤ 1/4) (hr : r*(1/4) ≤ 1)
    (ha : b.OpenPath c (r,p,y)) :
    b.rear c r p+(cutRef c (r,p,y)-offset c (r,p,y)-1) ≤ b.adjusted c (r,p,y) := by
  obtain ⟨hr',hm,hy',hg⟩ := hp
  have ht : r*(1/4) ∈ Icc (r*(p.m*y)) 1 := ⟨mul_le_mul_of_nonneg_left hy hr'.le,hr⟩
  have hl := mul_pos hr' (mul_pos hm hy')
  have ha' : allowed b c (p.stretch r) (r*(p.m*y)) 1 := ha.2.2.2
  have hh := cost_lower hs hr' hm hg hb hl ht le_rfl ha'
  rw [reference_cut c hr' hm y,reference_entrance c hr' hm hy'] at hh
  dsimp only [adjusted,total,zoom,largeEntry,rear]
  rw [cost_add (mul_pos hr' hm) hl ht ha']
  linarith

lemma Chart.adjusted_upper (hs : b.Sandwich c r p) (hp : LargePositive (r,p,y))
    (hb : p.b ≤ 0) (hl : largeEntry (r,p,y) < 1) (ha : b.OpenPath c (r,p,y)) :
    b.adjusted c (r,p,y) ≤ outletRef c (r,p,y)-offset c (r,p,y)+1 := by
  obtain ⟨hr',hm,hy',hg⟩ := hp
  have h : r*(p.m*y) ∈ Ioc (0:ℝ) 1 := ⟨mul_pos hr' (mul_pos hm hy'),hl.le⟩
  have hh := cost_upper hs hr' hm hg hb h ha.2.2.2
  rw [reference_entrance c hr' hm hy'] at hh
  dsimp only [adjusted,total,zoom,largeEntry,outletRef]
  linarith

end CrossZero.Horizontal
