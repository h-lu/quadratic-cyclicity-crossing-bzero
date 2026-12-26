module

public import CrossZero.UpperValid

@[expose] public section

/-! Normal levels v>0 near the edge give a transverse cut and
the projected foot identity on an open set of limiting turns. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Section
open Horizontal
variable {n : ℕ} {K : Set BasePoint} {v c a k s T M : ℝ} {b : Chart K n}

structure Cut (b : Chart K n) (c v a k T s : ℝ) : Prop where
  reg : Regular k T
  part : s ∈ Ioo 0 (root a k (E k T))
  level : along b c a k T s = v
  valid : near b c (atLimit a k) (trace a k T s)
  identity : ∀ᶠ x : Quad in 𝓝 (((a,k),T),s),
    label b c (embed x.1) (draw x) = foot x.1.1.1 x.1.1.2 x.1.2

lemma Cut.transverse (h : Cut b c v a k T s) :
    ∃ d < 0, HasDerivAt (along b c a k T) d s :=
  along_deriv h.reg h.part h.valid.here

lemma interval_near (h : Regular k T) (hs : s ∈ Ioo 0 (root a k (E k T))) :
    ∀ᶠ x : Quad in 𝓝 (((a,k),T),s), Regular x.1.1.2 x.1.2 ∧ x.2 ∈ Ioo 0 (endpointTime x.1) := by
  have ht := (h.root_c a 0).continuousAt.comp (x := (((a,k),T),s)) (f := Prod.fst) continuousAt_fst
  exact ((continuousAt_fst.fst.snd.prodMk continuousAt_fst.snd).eventually h.near).and
    ((continuousAt_snd.eventually (lt_mem_nhds hs.1)).and
      (continuousAt_snd.eventually_lt ht hs.2))

lemma near_identity (h : Regular k T) (hs : s ∈ Ioo 0 (root a k (E k T)))
    (he : ∀ᶠ x : Quad in 𝓝 (((a,k),T),s),
      ∀ t ∈ Icc x.2 (endpointTime x.1), near b c (embed x.1) (draw (x.1,t))) :
    Cut b c (along b c a k T s) a k T s := by
  refine ⟨h,hs,rfl,he.self_of_nhds s (left_mem_Icc.mpr hs.2.le),?_⟩
  filter_upwards [he,interval_near h hs] with x hx hr
  exact exact_label hr.1 hr.2 fun t ht => (hx t ht).here

lemma cuts (h : Regular k T)
    (he : near b c (atLimit a k) (trace a k T (root a k (E k T)))) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), ∃ s, Cut b c v a k T s := by
  let S := root a k (E k T)
  have hS : 0 < S := root_pos a k h.E_pos
  have ht := (show ContinuousAt (fun s : ℝ => (((a,k),T),s)) S by fun_prop).eventually
    (eventually_eventually_nhds.mpr (near_end h he))
  obtain ⟨r,hr,hi⟩ := (nhds_basis_Icc_pos S).eventually_iff.mp (ht.and (lt_mem_nhds hS))
  let u := S-r
  have hu : u < S := sub_lt_self _ hr
  have hu' : 0 < u := (hi (show u ∈ Icc (S-r) (S+r) from ⟨le_rfl,by linarith⟩)).2
  have hc : ContinuousOn (along b c a k T) (Icc u S) := fun t ht =>
    (along_c b c h (s := t) (a := a) ⟨hu'.trans_le ht.1,ht.2⟩).continuousWithinAt
  filter_upwards [Ioo_mem_nhdsGT (along_pos b c h (a := a) (s := u) ⟨hu',hu⟩)] with v hv
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' hu.le hc
    (show v ∈ Icc (along b c a k T S) (along b c a k T u) from
      ⟨(endpoint b c a h).trans_le hv.1.le,hv.2.le⟩)
  have hsS := hs.2.lt_of_ne (fun eq => hv.1.ne ((endpoint b c a h).symm.trans ((congrArg (along b c a k T) eq.symm).trans hs')))
  exact ⟨s,hs' ▸ near_identity h ⟨hu'.trans_le hs.1,hsS⟩
    (hi (show s ∈ Icc (S-r) (S+r) from ⟨hs.1,by linarith⟩)).1⟩

theorem sections (b : Chart (outer M) n) (hM : 1 ≤ M) (hp : ‖atLimit a k‖ < M)
    (h : Regular k T) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ v in 𝓝[>] (0:ℝ), ∃ s, Cut b c v a k T s :=
  (at_end b hM hp h).mono fun _ he => cuts h he

end CrossZero.UpperArc.Section
