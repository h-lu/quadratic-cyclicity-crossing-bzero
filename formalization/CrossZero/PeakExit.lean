module

public import CrossZero.PeakTransit
public import CrossZero.LineLimit

@[expose] public section

/-! At zero scale the contracting coordinate on an arbitrary
small outgoing section is exactly the offset from the limiting ray. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal
variable {a c U : ℝ} {e : Cap c a}

lemma ray (a : ℝ) : Ray a (-1) (pos (-a)) := by
  refine ⟨pos_pos _,?_⟩
  rw [cubic,pos_eq];ring

lemma inverse_pos (a : ℝ) : (pos (-a))⁻¹ = pos a :=
  inv_eq_of_mul_eq_one_left (mul_eq a)

namespace Frame
variable (u : Frame e)

def sectionPoint (U : ℝ) (x : Family) : Node := (x.1,U,x.2)
def out (U : ℝ) (x : Family) := u.plane x.1 (sectionPoint U x)
def startHeight (U : ℝ) := (u.out U (ref a,0)).2

@[fun_prop] lemma sectionPoint_c {n : ℕ∞ω} (U : ℝ) : ContDiff ℝ n (sectionPoint U) := by
  unfold sectionPoint;fun_prop

lemma out_c : ∀ᶠ U in 𝓝 (0:ℝ), ContDiffAt ℝ 16 (u.out U) (ref a,0) := by
  have hs : Tendsto (fun U : ℝ => sectionPoint U (ref a,0)) (𝓝 0) (𝓝 (tip a)) :=
    continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
  have ht : Tendsto footY (𝓝 (tip a)) (𝓝 (ref a,0)) := (footY_c (n := 1)).continuous.continuousAt
  filter_upwards [hs.eventually (u.back_c.eventually (by simp)),
    (ht.comp (u.back_t.comp hs)).eventually (e.height_c.eventually (by simp)),
    (u.level_t.comp hs).eventually (lt_mem_nhds one_pos)] with U hc he hp
  have hg := hc.comp (ref a,0) (f := sectionPoint U) (sectionPoint_c U).contDiffAt
  have hh : ContDiffAt ℝ 16 (fun x : Family => e.height (x.1,(u.back (sectionPoint U x)).2.1))
      (ref a,0) := he.comp (ref a,0) (f := fun x => footY (u.back (sectionPoint U x)))
        (footY_c.contDiffAt.comp _ (f := fun x => u.back (sectionPoint U x)) hg)
  have hd : ContDiffAt ℝ 16 (fun x : Family => d c x.1) (ref a,0) := by
    unfold d Settings.m Settings.δ;fun_prop
  exact (hg.snd.snd.neg.sub (hd.div hh hp.ne')).prodMk hh

lemma limiting : ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)),
    let q := (ref a,z)
    (pos a+pos (-a))*u.y q = z.1+z.2 ∧
    off (-1) (pos (-a)) (u.plane (ref a) q) = z.2 ∧
    (u.plane (ref a) q).2 = 1-u.y q := by
  have hs : Tendsto (fun z : Plane => (ref a,z)) (𝓝 (0,0)) (𝓝 (tip a)) :=
    continuousAt_const.prodMk continuousAt_id
  have hy : Tendsto u.y (𝓝 (tip a)) (𝓝 0) := by simpa using u.y_c.continuousAt.tendsto
  filter_upwards [hs.eventually u.forward,(hy.comp hs).eventually u.right.line,
    (hy.comp hs).eventually u.left.line] with z hz hf hg
  let q := (ref a,z)
  have h₁ : u.v q-u.g (ref a,u.y q) = z.1 := congrArg (fun z : Node => z.2.1) hz
  have h₂ : u.f (ref a,u.y q)-u.v q = z.2 := congrArg (fun z : Node => z.2.2) hz
  change u.f (ref a,u.y q) = u.y q*pos a at hf
  change u.g (ref a,u.y q) = u.y q*(-pos (-a)) at hg
  rw [hf] at h₂
  rw [hg] at h₁
  have hd : d c (ref a) = 0 := by simp [d,ref]
  change (pos a+pos (-a))*u.y q = z.1+z.2 ∧ _ ∧ _
  refine ⟨by nlinarith,?_,e.height_ref _⟩
  simp only [off,plane,back,Cap.place,hd,zero_mul,_root_.sub_zero,e.height_ref,base,
    div_eq_mul_inv,inverse_pos]
  change -u.v q+(1+ -1*(1-u.y q))*pos a = z.2
  linarith

lemma section_offset : ∀ᶠ U in 𝓝[>] (0:ℝ),
    Regular (-1) (u.startHeight U) ∧
    u.out U (ref a,0) = line (-1) (pos (-a)) (u.startHeight U) ∧
    ∀ᶠ w in 𝓝 (0:ℝ), off (-1) (pos (-a)) (u.out U (ref a,w)) = w := by
  have hs : Tendsto (fun U : ℝ => (U,(0:ℝ))) (𝓝[>] 0) (𝓝 (0,0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const)
  have hh : Tendsto (fun U => (ref a,U,(0:ℝ))) (𝓝[>] 0) (𝓝 (tip a)) :=
    tendsto_const_nhds.prodMk_nhds hs
  filter_upwards [self_mem_nhdsWithin,hs.eventually (eventually_eventually_nhds.mpr u.limiting),
    (u.level_t.comp hh).eventually (lt_mem_nhds one_pos)] with U hu he hp
  obtain ⟨hy,hoff,ht⟩ := he.self_of_nhds
  have hU : 0 < U := hu
  have h₀ : 0 < u.y (ref a,U,0) := pos_of_mul_pos_right (hy.trans_gt (by simpa using hU))
    (add_pos (pos_pos a) (pos_pos (-a))).le
  refine ⟨⟨hp,?_⟩,?_,?_⟩
  · change 0 < 1+ -1*(u.plane (ref a) (ref a,U,0)).2
    rw [ht];linarith
  · have h₁ := off_recover (-1) (pos (-a)) (u.out U (ref a,0))
    change off (-1) (pos (-a)) (u.out U (ref a,0)) = 0 at hoff
    rw [hoff,show ((0:ℝ),0) = (0:Plane) from rfl,add_zero] at h₁
    exact h₁
  have ht' : Tendsto (fun w : ℝ => (U,w)) (𝓝 0) (𝓝 (U,0)) := continuousAt_const.prodMk continuousAt_id
  exact (ht'.eventually he).mono fun _ h => h.2.1

end Frame
end CrossZero.UpperArc.Peak
