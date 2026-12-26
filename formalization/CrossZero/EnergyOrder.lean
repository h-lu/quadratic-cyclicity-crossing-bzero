module

public import CrossZero.UpperFootSmooth

@[expose] public section

/-! Order of the two limiting feet, and positivity of the
denominator in the ordinary comparison. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
variable {s t a b k e d : ℝ}

lemma Clear.raise (h : Clear a k s) (ha : a ≤ b) : Clear b k s := by
  refine ⟨h.1,fun u hu => (h.2 u hu).trans_le ?_⟩
  unfold D
  gcongr
  exact hu.1

lemma Clear.gap (h : Clear a k s) (hs : 0 < s) (ha : a < b) :
    I b k s < I a k s := by
  let f := fun t => I a k t - I b k t
  have hd (t) (ht : t ∈ Icc (0:ℝ) s) : HasDerivAt f (time a k t-time b k t) t :=
    (h.below ht).I_deriv.sub ((h.raise ha.le).below ht).I_deriv
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f _ hs
    (fun _ ht => (hd _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => hd _ (Ioo_subset_Icc_self ht))
  have hd' : D a k u < D b k u := by unfold D;gcongr;exact hu.1
  have hp := div_lt_div_of_pos_left hu.1 (h.2 u (Ioo_subset_Icc_self hu)) hd'
  have hv := (show 0 < time a k u-time b k u from sub_pos.mpr hp).trans_eq he
  simpa [f,div_pos_iff_of_pos_right hs] using hv

lemma root_strict (he : 0 < e) (ha : a < b) (k : ℝ) : root a k e < root b k e := by
  obtain ⟨hl,el⟩ := root_spec a k he
  obtain ⟨hr,er⟩ := root_spec b k he
  by_contra! h
  have hi := hl.gap (root_pos a k he) ha
  have hj := (hl.raise ha.le).mono.monotoneOn ⟨hr.1,h⟩ (right_mem_Icc.mpr hl.1) h
  exact hi.not_ge (el.trans_le (er.symm.trans_le hj))

lemma root_order (a k : ℝ) (hd : 0 < d) (h : d < e) : root a k d < root a k e := by
  obtain ⟨hl,el⟩ := root_spec a k hd
  obtain ⟨hr,er⟩ := root_spec a k (hd.trans h)
  by_contra! hn
  have hj := hl.mono.monotoneOn ⟨hr.1,hn⟩ (right_mem_Icc.mpr hl.1) hn
  exact h.not_ge (er.symm.trans_le (hj.trans_eq el))

lemma energy_strict (he : 0 < e) (ha : a < b) (k : ℝ) :
    atEnergy b k e < atEnergy a k e :=
  one_div_lt_one_div_of_lt (root_pos _ _ he) (root_strict he ha k)

lemma energy_anti (a k : ℝ) (hd : 0 < d) (h : d < e) :
    atEnergy a k e < atEnergy a k d :=
  one_div_lt_one_div_of_lt (root_pos _ _ hd) (root_order _ _ hd h)

lemma energy_smooth (a k : ℝ) (he : 0 < e) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) (fun x : Plane × ℝ => atEnergy x.1.1 x.1.2 x.2) ((a,k),e) :=
  contDiffAt_const.div (root_c a k he n) (root_pos a k he).ne'

lemma product_pos (a k : ℝ) (he : 0 < e) :
    0 < k+atEnergy (-a) k e * atEnergy a k e := by
  let l := atEnergy a k e
  let r := atEnergy (-a) k e
  have hl : 0 < l := energy_pos _ _ he
  have hr : 0 < r := energy_pos _ _ he
  have hi : (k+r*l)*(r+l) = r*cubic a k l + l*cubic (-a) k r := by unfold cubic;ring
  exact pos_of_mul_pos_left (hi.trans_gt (add_pos (mul_pos hr (cubic_pos a k he))
    (mul_pos hl (cubic_pos (-a) k he)))) (add_pos hr hl).le

end CrossZero.UpperArc
