module

public import CrossZero.LoopTrace

@[expose] public section

/-! A two-sided approximation of plane sets measured after
Poincaré embedding. It is stable under union and reflection. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Transition
open Saddle
variable {X : QuadField} {S T : Orbit} {p : Params} {z w b : Plane}
variable {v t u h a c ε Q : ℝ} {γ η : ℝ → Plane}
open Metric

def NearSet (S T : Orbit) (ε : ℝ) :=
  ∀ z ∈ S, ∃ w ∈ T, dist (poincareEmbed z) (poincareEmbed w) < ε
def Mutual (S T : Orbit) (ε : ℝ) := NearSet S T ε ∧ NearSet T S ε
def Converges {ι : Type*} (f : ι → Orbit) (F : Filter ι) (T : Orbit) :=
  ∀ ε > 0, ∀ᶠ i in F, Mutual (f i) T ε

lemma reflect_dist (z w : Plane) :
    dist (poincareEmbed (Params.reflect z)) (poincareEmbed (Params.reflect w)) =
    dist (poincareEmbed z) (poincareEmbed w) := by
  rw [PoincareDisc.dist_eq_arccos,PoincareDisc.dist_eq_arccos,inner_vec3,inner_vec3]
  simp [poincareEmbed,Params.reflect,neg_div]

lemma NearSet.reflect (h : NearSet S T ε) :
    NearSet (Params.reflect '' S) (Params.reflect '' T) ε := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨w,hw,he⟩ := h _ hz
  exact ⟨_,mem_image_of_mem _ hw,(reflect_dist z w).trans_lt he⟩

lemma NearSet.union {S' T' : Orbit} (h : NearSet S T ε) (h' : NearSet S' T' ε) :
    NearSet (S ∪ S') (T ∪ T') ε := by
  rintro z (hz|hz)
  · obtain ⟨w,hw,he⟩ := h _ hz
    exact ⟨w,Or.inl hw,he⟩
  obtain ⟨w,hw,he⟩ := h' _ hz
  exact ⟨w,Or.inr hw,he⟩

lemma Mutual.union {S' T' : Orbit} (h : Mutual S T ε) (h' : Mutual S' T' ε) :
    Mutual (S ∪ S') (T ∪ T') ε := ⟨h.1.union h'.1,h.2.union h'.2⟩

lemma Mutual.le (h : Mutual S T ε) (he : 0 < ε) :
    cycleHausdorffDist S (poincareEmbed '' T) ≤ ε := by
  apply hausdorffDist_le_of_mem_dist he.le
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hd⟩ := h.1 _ hz
    exact ⟨_,mem_image_of_mem _ hw,hd.le⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨w,hw,hd⟩ := h.2 _ hz
  exact ⟨_,mem_image_of_mem _ hw,hd.le⟩

variable {ι : Type*} {f g : ι → Orbit} {F : Filter ι}

lemma Converges.union (h : Converges f F S) (h' : Converges g F T) :
    Converges (fun i => f i ∪ g i) F (S ∪ T) := by
  intro ε he
  filter_upwards [h _ he,h' _ he] with i hi hj
  exact hi.union hj

lemma Converges.flip (h : Converges f F S) :
    Converges (fun i => Params.reflect '' f i) F (Params.reflect '' S) :=
  fun _ he => (h _ he).mono fun _ hi => ⟨hi.1.reflect,hi.2.reflect⟩

lemma Converges.approaches {f : ℝ → Orbit} {F : Filter ℝ} (h : Converges f F S) :
    Approaches f F S := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h _ (half_pos he)] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (show 0 ≤ cycleHausdorffDist _ _ from hausdorffDist_nonneg)]
  exact (hi.le (half_pos he)).trans_lt (half_lt_self he)

def normalized (x : Initial) (r : ℝ) :=
  trajectory x (bottomHit x).1 (r*(bottomHit x).1)

lemma normalized_image (x : Initial) (hr : Reaches x.1 x.2 Bottom) :
    leg x.1 x.2 = normalized x '' Icc (0:ℝ) 1 := by
  have ht : 0 < (bottomHit x).1 := hr.spec.1
  ext z
  constructor
  · rintro ⟨t,hm,rfl⟩
    exact ⟨t/(bottomHit x).1,⟨div_nonneg hm.1 ht.le,(div_le_one ht).mpr hm.2⟩,
      by rw [normalized,div_mul_cancel₀ _ ht.ne']⟩
  rintro ⟨r,hm,rfl⟩
  exact ⟨_,along_unit ht.le hm,rfl⟩

lemma leg_compare (h : Clear X z) (hd : (X.eval (bottomHit (X,z)).2).1 ≠ 0)
    (he : 0 < ε) :
    ∀ᶠ x : Initial in 𝓝 (X,z), Mutual (leg x.1 x.2) (leg X z) ε := by
  obtain ⟨γ,hγ,hz,_,_⟩ := leg_spec h.reaches
  have ht : 0 < (bottomHit (X,z)).1 := h.reaches.spec.1
  obtain ⟨hc,hh⟩ := h.smooth hd
  have hi := continuousAt_id.prodMk_nhds hc.fst.continuousAt
  filter_upwards [hh,hi.eventually (Segment.compare (x := (X,z)) hγ hz ht he)] with x hx hf
  have hu (r) (hr : r ∈ Icc (0:ℝ) 1) :
      dist (poincareEmbed (normalized x r)) (poincareEmbed (normalized (X,z) r)) < ε := by
    rw [normalized,normalized,trajectory_eq (x := (X,z)) hγ hz _ (along_unit ht.le hr)]
    exact hf r hr
  rw [normalized_image _ hx.reaches,normalized_image (X,z) h.reaches]
  constructor
  · rintro _ ⟨r,hr,rfl⟩
    exact ⟨_,mem_image_of_mem _ hr,hu r hr⟩
  rintro _ ⟨r,hr,rfl⟩
  exact ⟨_,mem_image_of_mem _ hr,(dist_comm _ _).trans_lt (hu r hr)⟩

end CrossZero.Transition
