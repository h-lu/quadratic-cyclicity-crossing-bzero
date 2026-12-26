module

public import CrossZero.PeakJets

@[expose] public section

/-! Exact conversion back to the finite scaled plane and the
original quadratic field, with a positive clock. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal Fiber
variable {a c : ℝ} {p : Settings} {e : Cap c a}

namespace Cap
variable (e : Cap c a)

def place (p : Settings) (w : Plane) : Plane :=
  (-w.2-d c p/e.height (p,w.1),e.height (p,w.1))

lemma tip_original (hc : 0 < c) (hm : 0 < p.m) {y : ℝ} (hy : 0 < e.height (p,y)) :
    original (c*p.m) (e.place p (y,0)) = upperTurn p.δ (e.height (p,y)/(c*p.m)^2) := by
  simp only [original,place,d,upperTurn,Prod.ext_iff,and_true]
  field_simp
  ring

set_option maxHeartbeats 700000 in
lemma convert_velocity {w : Plane} (hy : 0 < e.height (p,w.1))
    (hr : rest c p (e.height (p,w.1)) = w.1*e.H (p,w.1)) :
    (-e.acc p w.1 w.2-d c p*w.2/e.height (p,w.1)^2,-w.2) =
      (e.height (p,w.1))⁻¹ • scaled c p (e.place p w) := by
  simp only [acc,← hr,A,C,rest,drag,bend,n,d,b,B,scaled,place,Prod.smul_mk,smul_eq_mul,
    Prod.mk.injEq]
  constructor <;> field_simp <;> ring

lemma place_jet {w : Plane} (hy : 0 < e.height (p,w.1))
    (hr : rest c p (e.height (p,w.1)) = w.1*e.H (p,w.1)) :
    Jet (e.place p) w (w.2,e.acc p w.1 w.2)
      ((e.height (p,w.1))⁻¹ • scaled c p (e.place p w)) := by
  let v := (w.2,e.acc p w.1 w.2)
  have hi := Jet.identity w v
  have hh : Jet (fun z => e.height (p,z.1)) w v (-w.2) :=
    ((Jet.const w v (e.E p)).sub hi.fst).change (zero_sub _)
  have hd := (Jet.const w v (d c p)).div hh hy.ne'
  apply ((hi.snd.neg.sub hd).prod hh).change
  rw [← e.convert_velocity hy hr]
  simp only [v,zero_mul,zero_sub,mul_neg,neg_neg]

end Cap

namespace Frame
variable (u : Frame e)
def level (z : Node) := e.height (footY (u.back z))
def plane (p : Settings) (z : Node) := e.place p (u.back z).2
def lift (p : Settings) (z : Node) := original (c*p.m) (u.plane p z)
def duration (z : Node) := u.clock z * u.level z

lemma level_t : Tendsto u.level (𝓝 (tip a)) (𝓝 1) := by
  have ht : Tendsto footY (𝓝 (tip a)) (𝓝 (ref a,0)) := (footY_c (n := 1)).continuous.continuousAt
  have hh : Tendsto e.height (𝓝 (ref a,0)) (𝓝 1) := by
    simpa using e.height_c.continuousAt.tendsto
  exact hh.comp (ht.comp u.back_t)

lemma plane_jet : ∀ᶠ z in 𝓝 (tip a),
    Jet (u.plane z.1) z (u.direction z) ((u.duration z)⁻¹ • scaled c z.1 (u.plane z.1 z)) := by
  have ht : Tendsto footY (𝓝 (tip a)) (𝓝 (ref a,0)) := (footY_c (n := 1)).continuous.continuousAt
  filter_upwards [u.jet,u.level_t.eventually (lt_mem_nhds one_pos),
    (ht.comp u.back_t).eventually e.laws] with z hj hy hr
  have he := e.place_jet (p := z.1) (w := (u.back z).2) hy hr.2.2.2
  apply ((jet_scale he (u.clock z)⁻¹).comp (f := fun z => (u.back z).2) (x := z) hj.snd).change
  rw [smul_smul,duration,mul_inv]
  rfl

lemma lift_jet (hc : 0 < c) : ∀ᶠ z in 𝓝 (tip a), 0 < z.1.m →
    Jet (u.lift z.1) z (u.direction z)
      (((c*z.1.m)/u.duration z) • (z.1.actual c).field.eval (u.lift z.1 z)) := by
  filter_upwards [u.plane_jet] with z hj hm
  refine ((jet_scale (original_jet hc hm _) _).comp (f := u.plane z.1) (x := z) hj).change ?_
  rw [smul_smul,div_eq_mul_inv,mul_comm]
  rfl

end Frame
end CrossZero.UpperArc.Peak
