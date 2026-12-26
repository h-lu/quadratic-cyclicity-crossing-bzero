module

public import CrossZero.UpperClock
public import CrossZero.UpperCut
public import CrossZero.FiniteArc

@[expose] public section

/-! Smooth joint parametrisation of the actual scaled trajectory,
up to an independently variable duration. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {p : Settings} {c a k s T : ℝ} {z : Plane}

abbrev Trial := Family × ℝ
def launch (c : ℝ) (x : Trial) : FieldPoint :=
  ((x.1.1,x.2),startPoint c x.1.1 x.1.2)

def trial (c : ℝ) (x : Trial) := cart x.1.1.k (endMap (pathField c) (pathDomain c) (launch c x))

def refPath (a k T s t : ℝ) : Plane := (s*t,height a k T (s*t))

lemma reference (c : ℝ) (h : Regular k T) (hs : s ∈ Ioo 0 (root a k (E k T))) :
    Arc (pathField c) (pathDomain c) (atLimit a k,s)
      (startPoint c (atLimit a k) T) (refPath a k T s) := by
  have hi (t) (ht : t ∈ Icc (0:ℝ) 1) : s*t ∈ Ico (0:ℝ) (root a k (E k T)) :=
    ⟨mul_nonneg hs.1.le ht.1,(mul_le_of_le_one_right hs.1.le ht.2).trans_lt hs.2⟩
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) : Clear a k (s*t) :=
    (root_spec a k h.E_pos).1.below (Ico_subset_Icc_self (hi t ht))
  refine ⟨by simp [refPath],fun t ht => ?_,fun t ht => ?_⟩
  · have hp := h.height_pos a (hi t ht)
    have hb := h.base_height a (s*t)
    refine ⟨hb,?_,?_⟩
    · change 0 < speed c (atLimit a k) (refPath a k T s t)
      rw [speed_limit _ _ _ _ hb]
      exact mul_pos hp (hd t ht).pos
    · simpa only [refPath,m_limit,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using hp
  · have he : HasDerivAt (fun r => s*r) s t := by simpa using (hasDerivAt_id' t).const_mul s
    refine (he.prodMk (((hd t ht).height_deriv T).comp t he)).congr_deriv ?_
    change (_,_) = s • step c (atLimit a k) (refPath a k T s t)
    rw [step_limit _ _ _ _ (h.base_height a _) (h.height_pos a (hi t ht))]
    exact Prod.ext (mul_one s).symm (mul_comm _ _)

lemma trial_limit (c : ℝ) (h : Regular k T) (hs : s ∈ Ioo 0 (root a k (E k T))) :
    trial c ((atLimit a k,T),s) = trace a k T s := by
  have he := (reference c h hs).end_eq (path_c (r := 1) c)
  simp only [trial,launch,he,refPath,mul_one]
  rfl

set_option maxHeartbeats 600000 in
lemma trial_c (c : ℝ) (h : Regular k T) (hs : s ∈ Ioo 0 (root a k (E k T))) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) (trial c) ((atLimit a k,T),s) ∧
      ∀ᶠ x : Trial in 𝓝 ((atLimit a k,T),s),
        ∃ w, Arc (pathField c) (pathDomain c) (x.1.1,x.2) (startPoint c x.1.1 x.1.2) w ∧
          trial c x = cart x.1.1.k (w 1) := by
  have h₀ := (start_c (n := ↑(n+1:ℕ)) (p := atLimit a k) c h).comp
    ((atLimit a k,T),s) (f := Prod.fst) contDiffAt_fst
  have hl : ContDiffAt ℝ (n+1:ℕ) (launch c) ((atLimit a k,T),s) :=
    (contDiffAt_fst.fst.prodMk contDiffAt_snd).prodMk
      h₀
  obtain ⟨hc,he⟩ := (reference c h hs).local (n := n) (path_open c) (path_c c)
  have hf := hc.comp ((atLimit a k,T),s) (f := launch c) hl
  refine ⟨(hf.fst.neg.mul (contDiffAt_const.add
    (contDiffAt_fst.fst.snd.fst.fst.mul hf.snd))).prodMk hf.snd,?_⟩
  filter_upwards [hl.continuousAt.eventually he] with x hx
  obtain ⟨w,hw,hw'⟩ := hx
  exact ⟨w,hw,congrArg (cart x.1.1.k) hw'⟩

end CrossZero.UpperArc
