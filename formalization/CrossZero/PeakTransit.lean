module

public import CrossZero.PeakEntry

@[expose] public section

/-! From the actual upper turn to a transverse exit from the
moving saddle. All distances and exponents refer to the same field. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Peak.Frame
open Horizontal
variable {a c : ℝ} {e : Cap c a} {J : ℕ} {U : ℝ} {C : Node → ℝ}
  (u : Frame e)

def expo (p : Settings) := 1 + u.rate (p,0,0)
def turn (J : ℕ) (x : Family) := upperTurn x.1.δ (e.height (turnY J x)/(c*x.1.m)^2)

lemma rate_at : ContDiffAt ℝ 15 (fun p => u.rate (p,0,0)) (ref a) :=
  u.rate_c.comp (ref a) (f := fun p => (p,0,0)) (by fun_prop)

lemma expo_c : ContDiffAt ℝ 15 u.expo (ref a) := contDiffAt_const.add u.rate_at

lemma expo0 : u.expo (ref a) = 1+pos (-a)/pos a := by
  change 1 + u.rate (tip a) = _
  rw [u.rate0]

lemma turn_lift (hc : 0 < c) (hj : 0 < J) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m →
      u.lift x.1 (u.rect (turnData J x)) = turn (e := e) J x := by
  filter_upwards [(turnY_t a hj).eventually e.laws,(turnData_t a hj).eventually u.backward]
    with x hh hb hm
  rw [lift,plane,hb]
  exact e.tip_original hc hm ((sq_nonneg _).trans_lt hh.2.1)

namespace Entry
variable {u} (v : u.Entry J)

def factor (C : Node → ℝ) (x : Family) :=
  v.W x*(v.R x)^((J:ℝ)*u.rate (x.1,0,0))*C (v.data x)

lemma factor_c (hj : 0 < J) (hC : ContDiffAt ℝ 8 C (tip a)) :
    ContDiffAt ℝ 8 (v.factor C) (ref a,0) := by
  have h₁ : ContDiffAt ℝ 8 (fun x : Family => (J:ℝ)*u.rate (x.1,0,0)) (ref a,0) :=
    contDiffAt_const.mul ((u.rate_at.of_le (by norm_num : (8:ℕ∞ω) ≤ 15)).comp (ref a,0)
      (f := @Prod.fst Settings ℝ) contDiffAt_fst)
  rw [← v.data0 hj] at hC
  exact ((v.wc.of_le (by norm_num)).mul ((v.rc.of_le (by norm_num)).rpow h₁ v.rp.ne')).mul
    (hC.comp _ (f := v.data) (v.data_c.of_le (by norm_num)))

lemma factor_eq {x : Family} (ht : 0 < x.2) (hr : 0 < v.R x) :
    (v.data x).2.2*(v.data x).2.1^((J:ℝ)*u.rate (x.1,0,0))*C (v.data x) =
      x.2^((J:ℝ)*u.expo x.1)*v.factor C x := by
  simp only [factor,data,expo,Real.mul_rpow ht.le hr.le]
  rw [mul_add (J:ℝ),mul_one,rpow_add ht,rpow_natCast]
  ring

end Entry

structure Transit (J : ℕ) (U : ℝ) where
  A : Family → ℝ
  smooth : ContDiffAt ℝ 8 A (ref a,0)
  pos : 0 < A (ref a,0)
  fly : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 →
    Above (x.1.actual c).field (turn (e := e) J x)
      (u.lift x.1 (x.1,U^J,x.2^((J:ℝ)*u.expo x.1)*A x))

theorem transit (hc : 0 < c) (hj : 0 < J) (hn : 30 < (J:ℝ)*u.rate (tip a)) :
    ∀ᶠ U in 𝓝[>] (0:ℝ), Nonempty (u.Transit J U) := by
  obtain ⟨v⟩ := u.entry hj
  have hl := Ramified.law (p := ref a)
    (u.rate_c.of_le (by norm_num : (11:ℕ∞ω) ≤ 15)) hj hn (u.valid hc)
  filter_upwards [hl] with U h
  obtain ⟨C,hC,hp,hf⟩ := h
  refine ⟨⟨v.factor C,v.factor_c hj hC,mul_pos (mul_pos v.wp (rpow_pos_of_pos v.rp _)) (hp _),?_⟩⟩
  filter_upwards [(v.data_t hj).eventually hf,v.rc.continuousAt.eventually (lt_mem_nhds v.rp),
    v.wc.continuousAt.eventually (lt_mem_nhds v.wp),v.spec,u.turn_lift hc hj] with x hx hr hw he ht hm hy
  have h' : Ramified.Flight u.rate u.Valid x.1 ((v.data x).2.1^J,(v.data x).2.2)
      (U^J,(v.data x).2.2*(v.data x).2.1^((J:ℝ)*u.rate (x.1,0,0))*C (v.data x)) :=
    hx (mul_pos hy hr) (mul_pos (pow_pos hy J) hw)
  rw [v.factor_eq hy hr] at h'
  rw [← ht hm,he]
  exact u.flight hc hm h'

end CrossZero.UpperArc.Peak.Frame
