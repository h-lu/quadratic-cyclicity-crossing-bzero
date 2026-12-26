module

public import CrossZero.DoubleEnergy

@[expose] public section

/-! The normalized angle is τ√(1−B) times the projected angle.
Its positive transit domain depends only on a/√(1−B) and k. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v τ β w κ : ℝ} {p : Settings} {z : Plane} {x : Family}

def J (c : ℝ) (p : Settings) := Real.sqrt (1-Peak.B c p)
def scale (c : ℝ) (p : Settings) := J c p * slope c p
def tilt (c : ℝ) (p : Settings) := p.a/J c p
def D (c : ℝ) (p : Settings) (w : ℝ) := J c p ^ 2 * (w + tilt c p + p.k/w)

@[simp] lemma J_ref (c a : ℝ) : J c (ref a) = 1 := by
  simp [J,Peak.B,ref,atLimit,Settings.g]

@[simp] lemma scale_ref (c a : ℝ) : scale c (ref a) = 1 := by simp [scale]

@[simp] lemma tilt_ref (c a : ℝ) : tilt c (ref a) = a := by
  rw [tilt,J_ref,div_one]
  rfl

lemma D_ref (c : ℝ) (hw : 0 < w) : D c baseP w = f w := by
  simp only [D,baseP,J_ref,tilt_ref,show (ref (-2)).k = 1 from rfl,f]
  field_simp
  ring

lemma J_c (c a : ℝ) (n : ℕ) : ContDiffAt ℝ n (J c) (ref a) := by
  have he : 1-Peak.B c (ref a) ≠ 0 := by simp [Peak.B,ref,atLimit,Settings.g]
  unfold J Peak.B Settings.g
  fun_prop (disch := exact he)

lemma scale_c (c : ℝ) (n : ℕ) : ContDiffAt ℝ n (scale c) baseP :=
  (J_c c (-2) n).mul (slope_c c (-2) n)

lemma D_c (c : ℝ) (hw : 0 < w) (n : ℕ) :
    ContDiffAt ℝ n (fun x : Family => D c x.1 x.2) (baseP,w) := by
  have hj := (J_c c (-2) n).comp (baseP,w) (f := @Prod.fst Settings ℝ) contDiffAt_fst
  have hh : J c baseP ≠ 0 := by simp [baseP]
  exact (hj.pow 2).mul ((contDiffAt_snd.add (contDiffAt_fst.fst.snd.div hj hh)).add
    (contDiffAt_fst.snd.fst.fst.div contDiffAt_snd hw.ne'))

lemma regul (c a : ℝ) : ∀ᶠ p in 𝓝 (ref a), 0 < J c p ∧ J c p ^ 2 = 1-Peak.B c p ∧
    0 < slope c p ∧ p.k = slope c p * Pole.H c p := by
  have hh : Continuous (fun p : Settings => 1-Peak.B c p) := by unfold Peak.B Settings.g;fun_prop
  filter_upwards [hh.continuousAt.eventually (lt_mem_nhds (a := 0)
    (by simp [Peak.B,ref,atLimit,Settings.g])),slope_ok c a] with p hp he
  exact ⟨Real.sqrt_pos.mpr hp,Real.sq_sqrt hp.le,he⟩

lemma normalize_F (hj : 0 < J c p) (he : J c p ^ 2 = 1-Peak.B c p)
    (hs : 0 < slope c p) (hk : p.k = slope c p * Pole.H c p) (hu : 0 < u) :
    scale c p*F c (p,0,u) = D c p (scale c p*u) := by
  simp only [scale,F,Pole.move,grow,edge,zero_mul,_root_.sub_zero,mul_zero,
    zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_one,D,tilt,hk,← he]
  field_simp
  ring

namespace Retraction
variable (r : Retraction c)

def W (x : Bundle) := scale c x.1*r.P x
lemma W_c : ContDiffAt ℝ 16 r.W zeroX :=
  ((scale_c c 16).comp zeroX (f := @Prod.fst Settings Plane) contDiffAt_fst).mul r.pc

@[simp] lemma W_base (p : Settings) (u : ℝ) : r.W (p,0,u) = scale c p * u := by
  simp only [W,r.base]
@[simp] lemma W0 (u : ℝ) : r.W (baseP,0,u) = u := by simp [baseP]
lemma W_out : ∀ᶠ z in 𝓝 ((0:ℝ),(1:ℝ)), 0 ≤ z.1 → 1 ≤ z.2 → r.W (baseP,z) = z.2 := by
  filter_upwards [r.exact_outgoing] with z hz ht hu
  rw [W,hz ht hu];simp [baseP]

def flatten (x : Bundle) : Bundle := (x.1,x.2.1,r.W x)
def drift (c : ℝ) (x : Bundle) : Bundle := (0,x.2.1,D c x.1 x.2.2)

lemma flatten_c : ContDiffAt ℝ 16 r.flatten zeroX :=
  contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk r.W_c)
@[simp] lemma flatten0 : r.flatten zeroX = zeroX := by simp [flatten,zeroX]

lemma projected : ∀ᶠ x in 𝓝 zeroX, Jet r.flatten x (field c x) (drift c (r.flatten x)) := by
  filter_upwards [r.law,continuousAt_fst.eventually (regul c (-2)),
    continuousAt_fst.eventually ((scale_c c 1).eventually (by simp)),
    r.pc.continuousAt.eventually (lt_mem_nhds (a := 0) (by simp [zeroX,r.base]))]
    with x hx hh hs hp
  have hi := Jet.identity x (field c x)
  have hj : Jet (scale c) x.1 0 0 :=
    ⟨hs.differentiableAt (by simp),map_zero _⟩
  have hw := (hj.comp hi.fst).mul hx
  refine (hi.fst.prod (hi.snd.fst.prod hw)).change ?_
  exact Prod.ext rfl (Prod.ext rfl (by
    rw [zero_mul,add_zero];exact normalize_F hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 hp))

end Retraction
end CrossZero.UpperArc.Double
