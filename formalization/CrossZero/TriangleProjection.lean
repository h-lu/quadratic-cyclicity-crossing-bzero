module

public import CrossZero.TriangleLabel

@[expose] public section

/-! The larger simple root is the exact projected foot. The proof
uses squared distance at the singular end Y=0 and a sign interval
that persists when all the scaled data vary. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {p : Settings} {c k l y τ β a : ℝ} {z : Plane} {K : Set BasePoint} {n : ℕ}

lemma near_radial {E : Type} [TopologicalSpace E] {e : E} {P : E × ℝ → Prop}
    (h : ∀ᶠ x in 𝓝 (e,(0:ℝ)), P x) :
    ∀ᶠ x in 𝓝 (e,(0:ℝ)), ∀ t ∈ Icc 0 x.2, P (x.1,t) := by
  rw [nhds_prod_eq] at h ⊢
  obtain ⟨S,hS,V,hV,he⟩ := mem_prod_iff.mp h
  obtain ⟨r,hr,hi⟩ := (nhds_basis_Icc_pos (0:ℝ)).mem_iff.mp hV
  filter_upwards [prod_mem_prod hS ((nhds_basis_Icc_pos (0:ℝ)).mem_of_mem hr)] with x hx t ht
  exact he ⟨hx.1,hi ⟨(sub_le_self _ hr.le).trans ht.1,ht.2.trans hx.2.2⟩⟩

namespace Triangle
variable {b : Chart K n}

def Admissible (b : Chart K n) (c : ℝ) (p : Settings) (τ β l t : ℝ) :=
  0 < base τ t ∧ b.Valid (encode c p (line τ l t)) ∧ 0 < Section.label b c p (line τ l t)+l-β

lemma exact (h : Triangle c p τ β l) (hy : 0 ≤ y)
    (hv : ∀ t ∈ Icc 0 y, Admissible b c p τ β l t) :
    Section.label b c p (line τ l y) = l := by
  let F (t : ℝ) := proj b c p (line τ l t)-p.m*l
  have hd (t : ℝ) (ht : t ∈ Icc 0 y) := h.projected (hv t ht).1 (hv t ht).2.1
  have hc : ContinuousOn F (Icc 0 y) := fun t ht =>
    (((hd t ht).choose_spec.1.sub_const _).continuousAt).continuousWithinAt
  have he : F y = 0 := by
    apply radial_rigidity hy (by simp [F,h.proj_zero]) hc
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨D,hD,hE⟩ := hd t ht'
    refine ⟨D,hD.sub_const _,?_⟩
    have hp := mul_pos h.scale (Section.label_pos b c p (line_left h.sign (hv _ ht').1))
    have hp' : 0 < proj b c p (line τ l t) := by
      rw [proj_label b c p (line_left h.sign (hv _ ht').1)]
      exact hp
    apply nonpos_of_mul_nonneg_right _ (neg_neg_of_pos ht.1)
    rw [← mul_assoc,hE]
    have hh := mul_pos h.scale (hv _ ht').2.2
    have hi := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg c) hh.le) hp'.le) (sq_nonneg (F t))
    convert hi using 1
    unfold F
    ring
  have hz := line_left h.sign (hv y (right_mem_Icc.mpr hy)).1
  unfold F at he
  rw [proj_label b c p hz,← mul_sub] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h.scale.ne')

abbrev Info := Settings × ℝ × ℝ × ℝ
def start (a k l : ℝ) : Info := (atLimit a k,k,-a,l)
def Gate (b : Chart K n) (c : ℝ) (x : Info × ℝ) :=
  Admissible b c x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2

lemma gate (hl : 0 < l) (hp : 0 < 2*l+a)
    (hv : Section.near b c (atLimit a k) (line k l 0)) :
    ∀ᶠ x in 𝓝 (start a k l,(0:ℝ)), Gate b c x := by
  let u := (start a k l,(0:ℝ))
  let P (x : Info × ℝ) := (x.1.1,line x.1.2.1 x.1.2.2.2 x.2)
  have hc : ContinuousAt P u := by
    unfold P line base
    fun_prop (disch := exact hl.ne')
  have he : ContinuousAt (fun x : Info × ℝ => base x.1.2.1 x.2) u := by unfold base;fun_prop
  have h₀ : 0 < base k 0 := by simp [base]
  have hm := (Section.label_c b c (atLimit a k) (line_left hl h₀)).continuousAt.comp
    (x := u) (f := P) hc
  have hq : Section.label b c (atLimit a k) (line k l 0) = l := by
    have hh := Section.chi_edge b c a k (line k l 0) rfl
    rw [Section.chi_eq b c _ (line_left hl h₀),one_div,one_div,inv_inj,add_right_inj] at hh
    rw [hh,ratio,line,base]
    simp only [mul_zero,add_zero]
    field_simp
  have ht := (hm.add continuousAt_fst.snd.snd.snd).sub continuousAt_fst.snd.snd.fst
  have hs : 0 < Section.label b c (atLimit a k) (line k l 0)+l- -a := by linarith
  exact (he.eventually (lt_mem_nhds h₀)).and
    ((hc.eventually hv).and (ht.eventually (lt_mem_nhds hs)))

end Triangle
end CrossZero.UpperArc
