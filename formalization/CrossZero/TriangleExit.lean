module

public import CrossZero.PeakExit
public import CrossZero.TriangleBridge

@[expose] public section

/-! On the invariant triangle the outgoing saddle axis is contained
in the exact line, by a radial inequality at the moving saddle. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {n J N : ℕ}
  {b : Chart K (n+1)} {w : Weight b (N+1)} {x : Family}

open Fiber
def baseInfo (a : ℝ) := Triangle.start a (-1) (pos (-a))

namespace Frame
variable {e : Cap c a} (u : Frame e) {p : Settings} {U τ β l t : ℝ}

def witness (p : Settings) (τ l : ℝ) (t : ℝ) := barrier τ l (u.out t (p,0))

lemma equation (h : Triangle c p τ β l)
    (hj : Jet (u.plane p) (p,t,0) (u.direction (p,t,0))
      ((u.duration (p,t,0))⁻¹ • scaled c p (u.out t (p,0)))) :
    ∃ D : ℝ, HasDerivAt (u.witness p τ l) D t ∧ t*D =
      (u.duration (p,t,0))⁻¹*cofactor c p τ l (u.out t (p,0))*u.witness p τ l t := by
  have hi := (jet_scale (h.jet (u.out t (p,0))) _).comp (f := u.plane p) (x := (p,t,0)) hj
  have hs := (hasDerivAt_const t p).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ)))
  have hd := hi.diff.hasFDerivAt.comp_hasDerivAt t hs
  refine ⟨_,hd,?_⟩
  have he := hi.eq
  have hh : u.direction (p,t,0) = t • ((0,1,0) : Node) := by
    simp [direction]
  rw [hh,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at he
  exact he

def follows (x : Triangle.Info × ℝ) :=
  Triangle.On c x.1.1 x.1.2 → ∃ D A : ℝ, HasDerivAt
    (u.witness x.1.1 x.1.2.1 x.1.2.2.2) D x.2 ∧
    x.2*D = A*u.witness x.1.1 x.1.2.1 x.1.2.2.2 x.2 ∧ A < 0

lemma nearby (hc : 0 < c) : ∀ᶠ x in 𝓝 (baseInfo a,(0:ℝ)), u.follows x := by
  let q := (baseInfo a,(0:ℝ))
  let j := fun x : Triangle.Info × ℝ => (x.1.1,x.2,(0:ℝ))
  have ht : Tendsto j (𝓝 q) (𝓝 (tip a)) :=
    continuousAt_fst.fst.prodMk (continuousAt_snd.prodMk continuousAt_const)
  let F (x : Triangle.Info × ℝ) := cofactor c x.1.1 x.1.2.1 x.1.2.2.2 (u.out x.2 (x.1.1,0))
  have hY : Tendsto (fun x => u.level (j x)) (𝓝 q) (𝓝 1) := u.level_t.comp ht
  have hy : ContinuousAt (fun x => u.level (j x)) q := by
    change Tendsto _ _ (𝓝 (u.level (tip a)))
    rw [level,u.back_tip]
    change Tendsto _ _ (𝓝 (e.height (ref a,0)))
    simpa using hY
  have hv : ContinuousAt (fun x => u.v (j x)) q := u.v_c.continuousAt.tendsto.comp ht
  have hn : u.level (j q) ≠ 0 := by
    change u.level (tip a) ≠ 0
    rw [level,u.back_tip]
    change e.height (ref a,0) ≠ 0
    simp
  have hd : ContinuousAt (fun x : Triangle.Info × ℝ => Peak.d c x.1.1) q := by
    unfold Peak.d Settings.m Settings.δ;fun_prop
  have ho : ContinuousAt (fun x : Triangle.Info × ℝ => u.out x.2 (x.1.1,0)) q :=
    (hv.neg.sub (hd.div hy hn)).prodMk hy
  have hf : ContinuousAt F q := by unfold F cofactor Settings.m Settings.g;fun_prop
  have hf' : F q < 0 := by
    change cofactor c (ref a) (-1) (pos (-a)) (u.plane (ref a) (tip a)) < 0
    rw [plane,u.back_tip]
    simp only [cofactor,Cap.place,tip,e.height_ref]
    simpa [ref,atLimit,Settings.m,Settings.g] using pos_pos (-a)
  filter_upwards [ht.eventually u.plane_jet,ht.eventually (u.valid hc),hf.eventually (gt_mem_nhds hf')]
    with x hj hx hn h
  obtain ⟨D,hD,hE⟩ := u.equation h hj
  exact ⟨D,_,hD,hE,mul_neg_of_pos_of_neg (inv_pos.mpr hx.2.1) hn⟩

lemma triangle (hc : 0 < c) : ∀ᶠ U in 𝓝 (0:ℝ), ∀ᶠ x in 𝓝 (baseInfo a),
    0 < U → Triangle.On c x.1 x.2 →
      barrier x.2.1 x.2.2.2 (u.out U (x.1,0)) = 0 := by
  have he := near_radial (u.nearby hc)
  have hh : Tendsto (fun U : ℝ => (baseInfo a,U)) (𝓝 0) (𝓝 (baseInfo a,0)) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hh.eventually (eventually_eventually_nhds.mpr he)] with U hU
  have ht : ContinuousAt (fun x : Triangle.Info => (x,U)) (baseInfo a) := by fun_prop
  filter_upwards [ht.eventually hU] with x hx hu h
  let F := u.witness x.1 x.2.1 x.2.2.2
  have hd (t : ℝ) (ht : t ∈ Icc 0 U) := hx t ht h
  have hz : F 0 = 0 := by
    obtain ⟨D,A,_,he,hn⟩ := hd 0 (left_mem_Icc.mpr hu.le)
    exact (mul_eq_zero.mp (he.symm.trans (zero_mul _))).resolve_left hn.ne
  apply radial_rigidity (F := F) hu.le hz
  · intro t ht
    obtain ⟨_,_,h,_,_⟩ := hd t ht
    exact h.continuousAt.continuousWithinAt
  intro t ht
  obtain ⟨D,A,hD,hE,hn⟩ := hd t (Ioo_subset_Icc_self ht)
  refine ⟨D,hD,nonpos_of_mul_nonpos_right ?_ ht.1⟩
  change t*(D*F t) ≤ 0
  rw [← mul_assoc,show t*D = A*F t from hE,mul_assoc,← sq]
  exact mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg _)

end Frame
end CrossZero.UpperArc.Peak
