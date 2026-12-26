module

public import CrossZero.LineProjection

@[expose] public section

/-! Division of the limiting projected label by a transverse
offset from the outgoing line. The quotient has a positive value
at the endpoint. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Section
open Horizontal Saddle
variable {n : ℕ} {K : Set BasePoint} {c a k l y : ℝ} {b : Horizontal.Chart K n}

def shift (k l : ℝ) (x : Plane) := line k l x.1+(x.2,0)
def shifted (b : Horizontal.Chart K n) (c a k l : ℝ) (x : Plane) :=
  label b c (atLimit a k) (shift k l x)

lemma shifted_c (b : Horizontal.Chart K n) (c : ℝ) (h : Ray a k l) :
    ContDiffAt ℝ (n+1:ℕ) (shifted b c a k l) (0,0) := by
  have hp : (shift k l (0,0)).1 < 0 := by
    simpa only [shift,Prod.fst_add,add_zero] using line_left h.pos (show 0 < base k 0 by simp [base])
  exact (label_c b c _ hp).comp ((0:ℝ),0) (f := fun x => (atLimit a k,shift k l x))
    (by unfold shift;fun_prop)

lemma shifted_edge (b : Horizontal.Chart K n) (c : ℝ) (h : Ray a k l) :
    ∀ᶠ x in 𝓝 (0:ℝ), shifted b c a k l (0,x) = -1/(-1/l+x) := by
  have ht : ContinuousAt (fun x : ℝ => -1/l+x) 0 := by fun_prop
  filter_upwards [ht.eventually (gt_mem_nhds
    (show -1/l+(0:ℝ) < 0 by simpa using div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) h.pos))]
    with x hx
  have hx' : (shift k l (0,x)).1 < 0 := by simpa [shift,line,base] using hx
  have he := chi_edge b c a k (shift k l (0,x)) (by simp [shift,line])
  rw [chi_eq b c _ hx',one_div,one_div,inv_inj,add_right_inj] at he
  simpa [shifted,ratio,shift,line,base] using he

lemma shifted_deriv (b : Horizontal.Chart K n) (c : ℝ) (h : Ray a k l) :
    0 < lastD (shifted b c a k l) (0,0) := by
  have hl := h.pos
  have hh : -1/l+(0:ℝ) ≠ 0 := by simp [hl.ne']
  have hd := ((hasDerivAt_const (0:ℝ) (-1:ℝ)).div
    ((hasDerivAt_id' (0:ℝ)).const_add (-1/l)) hh).congr_of_eventuallyEq (shifted_edge b c h)
  change 0 < deriv (fun x => shifted b c a k l (0,x)) 0
  rw [hd.deriv]
  exact div_pos (by ring_nf;norm_num) (sq_pos_of_ne_zero hh)

lemma offset_factor (b : Horizontal.Chart K (n+1)) (h : Ray a k l)
    (hv : near b c (atLimit a k) (line k l 0)) :
    ∃ A : Plane → ℝ, ∀ᶠ z in 𝓝 (line k l 0), 0 < A z ∧ ContDiffAt ℝ (n+1:ℕ) A z ∧
      (0 < z.2 → label b c (atLimit a k) z = l + off k l z*A z) := by
  obtain ⟨F,he,hc,hr⟩ := factor_last (n := n) (shifted_c b c h)
  have hp := he.trans_gt (shifted_deriv b c h)
  let g := fun z : Plane => (z.2,off k l z)
  have hg : ContDiff ℝ (n+1:ℕ) g := by unfold g off base;fun_prop
  have ht : Tendsto g (𝓝 (line k l 0)) (𝓝 (0,0)) := by
    simpa only [g,off_zero] using! hg.continuous.tendsto (line k l 0)
  have hl : ∀ᶠ y in 𝓝 (0:ℝ), 0 ≤ y → label b c (atLimit a k) (line k l y) = l :=
    eventually_nhdsWithin_iff.mp (line_label h hv)
  refine ⟨F ∘ g,?_⟩
  filter_upwards [ht.eventually hr,ht.eventually (hc.eventually (by simp)),
    ht.eventually (hc.continuousAt.eventually (lt_mem_nhds hp)),ht.fst_nhds.eventually hl] with z hz hf hp' hl'
  refine ⟨hp',hf.comp _ (f := g) hg.contDiffAt,fun hy => ?_⟩
  have he' : shift k l (g z) = z := (off_recover k l z).symm
  have hu : shift k l ((g z).1,0) = line k l z.2 := by simp [shift,g]
  unfold shifted at hz
  rw [he',hu,hl' hy.le] at hz
  exact hz

end CrossZero.UpperArc.Section
