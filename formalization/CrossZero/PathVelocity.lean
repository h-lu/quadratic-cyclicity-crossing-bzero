module

public import CrossZero.PathDerivative

@[expose] public section

/-! Divide out the lower power of the distance in the derivative.
The resulting function has a positive value at a genuine endpoint
of any member of the path. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}

def slide (x : Full) (t : ℝ) : Full := atPath x.1.1.1 t x.1.2 x.2
def Dt (F : Full → ℝ) (x : Full) := deriv (fun t => F (slide x t)) x.1.1.2

section
variable {J : ℕ} {M : ℝ} {b : Chart (outer M) (8+1)} {w : Weight b (3+1)}
  (f : Peak.Shot w c v a J)

def weightD (z : Family) := lastD (w.tail c (fixedV v)) (f.entry z) * (f.L z*f.U z*(J:ℝ))

lemma weightD_c : ContDiffAt ℝ 7 (weightD f) (Peak.ref a,0) := by
  have hh := w.tail_c (by decide) f.exit f.norm (Peak.pos_pos (-a)).le
    (V := fixedV v) contDiffAt_const
  rw [← f.entry₀] at hh
  exact (((lastD_smooth (n := 9) hh).of_le (by norm_num : (7:ℕ∞ω) ≤ 9)).comp _ (f := f.entry)
    (f.entry_c.of_le (by norm_num))).mul
      (((f.L_c.of_le (by norm_num)).mul f.U_c).mul contDiffAt_const)

lemma weightD_positive : ∀ᶠ z in 𝓝 (Peak.ref a,(0:ℝ)), 0 < z.1.m → f.openAt z →
    0 < weightD f z := by
  have he := f.entry_c.continuousAt.tendsto
  rw [f.entry₀] at he
  have hr := w.denominator_near (by decide) f.exit f.norm (Peak.pos_pos (-a)).le
    (V := fixedV v) f.level.1 contDiffAt_const
  have hm : ContinuousAt (fun x : Family => x.1.m*f.L x) (Peak.ref a,0) :=
    continuousAt_fst.fst.fst.mul f.L_c.continuousAt
  have hv : (Peak.ref a).m*f.L (Peak.ref a,0) < 1 := by simp [Peak.ref]
  filter_upwards [continuousAt_fst.eventually f.valid,he.eventually hr,
    f.L_c.continuousAt.eventually (lt_mem_nhds f.Lp),
    f.U_c.continuousAt.eventually (lt_mem_nhds f.Up),hm.eventually (gt_mem_nhds hv)]
      with z h hl hL hU hb hp ho
  have hd := ((h hp).oriented zero_lt_one ⟨mul_pos hp hL,hb⟩ hl.1 hl.2.1 ho).1
  exact mul_pos hd (mul_pos (mul_pos hL hU) (by exact_mod_cast f.power))

lemma tail_deriv {z : Family} (h : f.Live z) :
    HasDerivAt (fun t => f.tail (z.1,t)) (f.u.weight J z/z.2 * weightD f z) z.2 := by
  have hd := (lastD_eq (n := 9) (g := w.tail c (fixedV v)) (x := (z.1,f.L z))
    h.good.tail_c).comp_of_eq z.2 h.motion rfl
  apply hd.congr_deriv
  unfold weightD Peak.Shot.entry Peak.Shot.speed
  ring

end

namespace Setup
variable (P : Setup)

def gap (x : Full) := (P.J:ℝ) * Peak.gap P.l P.j (coord x).1
def rise (x : Full) := weightD P.l (coord x) - x.1.1.2 ^ P.gap x * weightD P.j (swap (coord x))

lemma gap_pos : 0 < P.gap 0 := by
  have hj : (0:ℝ) < P.J := by exact_mod_cast P.power
  unfold gap
  rw [coord_zero,Peak.gap_exact P.l P.j |>.self_of_nhds,P.l.multiplier₀]
  simp only [Peak.drag,Peak.b,Peak.d,Peak.B,Peak.ref,atLimit,Settings.m,Settings.a,
    zero_pow (by norm_num : 3 ≠ 0),mul_zero,zero_mul,zero_div,add_zero,_root_.sub_zero,one_mul]
  exact mul_pos hj (add_pos (Peak.pos_pos _) (Peak.pos_pos _))

lemma gap_c : ContDiffAt ℝ 15 P.gap 0 := by
  have h := P.j.u.expo_c
  rw [← Peak.flip_ref] at h
  have hg : ContDiffAt ℝ 15 (Peak.gap P.l P.j) (Peak.ref 1) :=
    (h.comp _ (f := Settings.flip) Settings.flip_c.contDiffAt).sub P.l.u.expo_c
  rw [show Peak.ref 1 = (coord 0).1 by rw [coord_zero]] at hg
  exact contDiffAt_const.mul (hg.comp _ (f := fun x => (coord x).1) coord_c.contDiffAt.fst)

lemma rise_c : ∀ᶠ x in 𝓝 (0:Full), ContinuousAt P.rise x ∧
    (0 < x.1.1.1 → x.1.1.2 = 0 → 0 < P.rise x) := by
  obtain ⟨C,D,he⟩ := P.passages
  filter_upwards [coord_limit.eventually (weightD_positive P.l),he,
    coord_limit.eventually ((weightD_c P.l).eventually (by simp)),
    ((Peak.swap_t _).comp coord_limit).eventually ((weightD_c P.j).eventually (by simp)),
    P.gap_c.eventually (by simp),
    P.gap_c.continuousAt.eventually (lt_mem_nhds P.gap_pos)]
    with x hw h hl hr hg hp
  constructor
  · exact (hl.continuousAt.comp (f := coord) (coord_c (s := 1)).continuous.continuousAt).sub
      ((continuousAt_fst.fst.snd.rpow hg.continuousAt (Or.inr hp)).mul
        (hr.continuousAt.comp (f := fun x => swap (coord x))
          ((swap_c (r := 1)).comp coord_c).continuous.continuousAt))
  intro hm ht
  rw [rise,ht,Real.zero_rpow hp.ne',zero_mul,_root_.sub_zero]
  exact hw (by rwa [coord_m]) (h hm).1.domain

lemma weights (ht : 0 < x.1.1.2) : P.j.u.weight P.J (swap (coord x)) =
    P.l.u.weight P.J (coord x) * x.1.1.2 ^ P.gap x := by
  simp only [Peak.Frame.weight,swap,coord_t,max_eq_left ht.le,gap,Peak.gap]
  rw [← Real.rpow_add ht]
  congr 1
  ring

lemma motion (h : P.Live x) (ht : 0 < x.1.1.2) :
    HasDerivAt (fun t => P.F (slide x t))
      (P.l.u.weight P.J (coord x)/x.1.1.2 * P.rise x) x.1.1.2 := by
  have hd := ((tail_deriv P.l h.both.left).sub
    (tail_deriv (z := swap (coord x)) P.j h.both.right)).const_add (x.2*Center.shift P.b P.c (coord x))
  apply hd.congr_deriv
  rw [P.weights ht,rise,show (swap (coord x)).2 = x.1.1.2 from rfl,coord_t]
  ring

lemma increasing (h : P.Live x) (ht : 0 < x.1.1.2) (hp : 0 < P.rise x) :
    0 < Dt P.F x := by
  rw [Dt,(P.motion h ht).deriv]
  exact mul_pos (div_pos (P.l.weight_pos ht) ht) hp

lemma R_deriv (h : P.Live (z,0)) :
    0 < deriv (fun t => P.TR ((z.1.1,t),z.2)) z.1.2 := by
  have hr := h.both.right
  have hd := tail_deriv P.j hr
  have hp := mul_pos (div_pos (P.j.weight_pos hr.good.time) hr.good.time)
    (mul_pos hr.tail_slope (mul_pos (mul_pos hr.good.sign hr.good.unit)
      (show 0 < (P.J:ℝ) by exact_mod_cast P.power)))
  exact hd.deriv.trans_gt hp

end Setup
end CrossZero.Transition
