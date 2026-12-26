module

public import CrossZero.PoleFlight

@[expose] public section

/-! A regular entry from the actual upper turn. One fixes any
incoming angle before the first root on the limiting equator. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Fiber Equator
open Saddle hiding ref tip
variable {a c l u s t v τ β : ℝ} {p : Settings} {z : Plane} {x : Family}

def denom (c : ℝ) (x : Family) (z : Plane) := x.2+slope c x.1*z.2
def incoming (c : ℝ) (x : Family) (z : Plane) : Plane :=
  (x.2*(denom c x z)⁻¹,z.1*(x.2+z.2)/denom c x z)

lemma match_read (hs : 0 < x.2) (ht : 0 < slope c x.1) (he : 0 < denom c x z) :
    readOut c x.1 (incoming c x z) = Equator.read c x z := by
  have hh := show denom c x z = x.2+slope c x.1*z.2 from rfl
  unfold readOut Equator.read
  congr 1
  simp only [Prod.ext_iff,loc,incoming,xy,cart,base]
  constructor <;> field_simp
  linarith

structure Intro (c a u : ℝ) where
  R : Family → ℝ
  A : Family → ℝ
  rc : ContDiffAt ℝ 16 R (tip a)
  ac : ContDiffAt ℝ 16 A (tip a)
  rp : 0 < R (tip a)
  a0 : A (tip a) = u
  move : ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 →
    Above (x.1.actual c).field (upperTurn x.1.δ (top c x))
      (readOut c x.1 (x.2*R x,A x))

theorem intro_arc (hc : 0 < c) (hd : Clear a 1 u) (hu : 0 < u) :
    Nonempty (Intro c a u) := by
  obtain ⟨hf,hg⟩ := travel_of_clear hc hd hu 15
  let f (x : Family) := travel c (x,u)
  let D (x : Family) := denom c x (f x)
  have hh : ContDiffAt ℝ 16 (fun x : Family => (x,u)) (tip a) := contDiffAt_id.prodMk contDiffAt_const
  have hz : f (tip a) = (u,Real.exp (-I a 1 u)) := travel_zero c hd hu
  have hp : 0 < D (tip a) := by
    rw [show D (tip a) = denom c (tip a) (f (tip a)) from rfl,hz]
    simpa [denom,tip] using Real.exp_pos (-I a 1 u)
  have ht : ContDiffAt ℝ 16 (fun x : Family => slope c x.1) (tip a) :=
    (slope_c c a 16).comp (tip a) (f := @Prod.fst Settings ℝ) contDiffAt_fst
  have h : ContDiffAt ℝ 16 f (tip a) := hf.comp (tip a) (f := fun x => (x,u)) hh
  have hD : ContDiffAt ℝ 16 D (tip a) := contDiffAt_snd.add (ht.mul h.snd)
  refine ⟨⟨fun x => (D x)⁻¹,fun x => (f x).1*(x.2+(f x).2)/D x,hD.inv hp.ne',
    (h.fst.mul (contDiffAt_snd.add h.snd)).div hD hp.ne',inv_pos.mpr hp,?_,?_⟩⟩
  · simp only [D,denom,hz]
    simp only [tip,slope_ref,one_mul,zero_add,mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  filter_upwards [hh.continuousAt.eventually hg,hD.continuousAt.eventually (lt_mem_nhds hp),
    ht.continuousAt.eventually (lt_mem_nhds (a := 0) (by simp [tip]))] with x hx he ht hm hs
  have H := hx hm hs
  change Above _ _ (Equator.read c x (f x)) at H
  rwa [← match_read hs ht he] at H

end CrossZero.UpperArc.Pole
