import TriangleGeometry

namespace TriCount
open Finset

def realz (n k : ℕ) (p q r : Point) :=
  det (q-p) (r-p) ≠ 0 ∧ (embed ⁻¹' frontier (triangle p q r)).ncard = n ∧
    (embed ⁻¹' interior (triangle p q r)).ncard = k
def C (p q r : Point) := Collinear ℝ (embed '' (embed ⁻¹' interior (triangle p q r)))

lemma transport {n k : ℕ} {p q r : Point} (ht : realz n k p q r)
    (f : Point ≃ Point)
    (hd : ∀ x y z, det (f y - f x) (f z - f x) = det (y-x) (z-x)) :
    realz n k (f p) (f q) (f r) ∧ (C (f p) (f q) (f r) ↔ C p q r) := by
  have hdet := ht.1
  have hdet' : det (f q - f p) (f r - f p) ≠ 0 := by rw [hd]; exact hdet
  have he : interiorPoints (f p) (f q) (f r) = f '' interiorPoints p q r := by
    ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    simp only [Set.mem_image, f.injective.eq_iff, exists_eq_right]
    simp only [interiorPoints,Set.mem_ofPred_eq,coords,det_embed,hd]
  obtain ⟨hi,hb,⟨_,_,hk⟩,_⟩ := count_and_geometry hdet
  obtain ⟨hi',hb',⟨_,_,hk'⟩,_⟩ := count_and_geometry hdet'
  rw [hd,he,Set.ncard_image_of_injective _ f.injective] at hk'
  have hu := ht.2
  rw [← hi,← hb] at hu
  refine ⟨⟨hdet',?_,?_⟩,?_⟩
  · rw [← hb']; omega
  · rw [← hi',he,Set.ncard_image_of_injective _ f.injective]; exact hu.2
  · rw [C,C,← hi,← hi',he,real_collinear_iff,real_collinear_iff,col_map f hd]

lemma linStep {n k : ℕ} {p q : Point} (ht : realz n k 0 p q)
    (a b c d : ℤ) (h : a*d-b*c=1) :
    let f := unimodular a b c d h
    realz n k 0 (f p) (f q) ∧ (C 0 (f p) (f q) ↔ C 0 p q) := by
  let f := unimodular a b c d h
  have hz : f 0 = 0 := by ext <;> simp [f,unimodular]
  have hs (x y : Point) : f y - f x = f (y-x) := by
    ext <;> simp [f,unimodular] <;> ring
  have H := transport ht f (fun x y z => by rw [hs,hs]; exact det_unimodular _ _ _ _ h _ _)
  rw [hz] at H
  exact H

end TriCount

namespace TriCount

lemma orientation {n k : ℕ} {p q r : Point} (ht : realz n k p q r) :
    ∃ u v, realz n k 0 u v ∧ 0 < det u v ∧ (C 0 u v ↔ C p q r) := by
  let f : Point ≃ Point := Equiv.subRight p
  have hs (x y : Point) : f y - f x = y-x := sub_sub_sub_cancel_right _ _ _
  have hh := transport ht f (fun x y z => by rw [hs,hs])
  rw [show f p = 0 from sub_self p] at hh
  have hd := hh.1.1
  rw [sub_zero,sub_zero] at hd
  rcases hd.lt_or_gt with h|h
  · have he : triangle 0 (f r) (f q) = triangle 0 (f q) (f r) := by
      unfold triangle
      rw [Set.pair_comm (embed (f r))]
    have hy : 0 < det (f r) (f q) := by rw [det_swap]; omega
    refine ⟨f r,f q,⟨by simpa using hy.ne',?_,?_⟩,hy,?_⟩
    · rw [he]; exact hh.1.2.1
    · rw [he]; exact hh.1.2.2
    · unfold C; rw [he]; exact hh.2
  · exact ⟨f q,f r,hh.1,h,hh.2⟩

/-- Translate, orient, straighten the base by Bezout and shear the apex into the fundamental interval. -/
lemma normal {n k : ℕ} {p q r : Point} (ht : realz n k p q r) :
    ∃ d h a : ℕ, 0 < d ∧ 0 < h ∧ a < h ∧ realz n k 0 (d,0) (a,h) ∧
      (C 0 (d,0) (a,h) ↔ C p q r) := by
  obtain ⟨u,v,hu,hv,hc⟩ := orientation ht
  obtain ⟨A,B,F,G,g,b,H,hD,hg,hH,he,hf⟩ := normalize_edge u v hv
  have hl := linStep hu A B F G hD
  dsimp only at hl
  rw [he,hf] at hl
  have hs := linStep hl.1 1 (-(b/H)) 0 1 (by ring)
  dsimp only at hs
  let a := b % H
  have ha : 0 ≤ a := Int.emod_nonneg _ hH.ne'
  have hb : a < H := Int.emod_lt_of_pos _ hH
  have hx : b + -(b/H)*H = a := by unfold a; rw [Int.emod_def]; ring
  simp only [unimodular,Equiv.coe_fn_mk,one_mul,zero_mul,mul_zero,add_zero,zero_add,hx] at hs
  refine ⟨g.toNat,H.toNat,a.toNat,by omega,by omega,by omega,?_⟩
  rw [Int.toNat_of_nonneg hg.le,Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hH.le]
  exact ⟨hs.1,hs.2.trans (hl.2.trans hc)⟩

end TriCount

namespace TriCount
open Finset

def bd (d h a : ℕ) := d + Nat.gcd a h + Nat.gcd (max a d - min a d) h

lemma detNorm (d h a : ℕ) : det (((d:ℤ),0) - (0:Point)) (((a:ℤ),(h:ℤ)) - 0) = (d:ℤ)*h := by
  simp [det]

lemma bdNorm (d h a : ℕ) (hd : 0 < d) (hh : 0 < h) :
    (embed ⁻¹' frontier (triangle 0 (d,0) (a,h))).ncard = bd d h a := by
  have he : det (((d:ℤ),0) - (0:Point)) (((a:ℤ),(h:ℤ)) - 0) ≠ 0 := by
    rw [detNorm]; positivity
  obtain ⟨_,hb,_,hc⟩ := count_and_geometry he
  rw [← hb,hc]
  have ha : ((a:ℤ)-d).natAbs = max a d - min a d := by omega
  simp [bd,edgeContent,Int.gcd,ha,Nat.add_right_comm]

lemma realz_iff (n k d h a : ℕ) (hd : 0 < d) (hh : 0 < h) :
    realz n k 0 (d,0) (a,h) ↔ bd d h a = n ∧ d*h+2 = 2*k+n := by
  have he : det (((d:ℤ),0) - (0:Point)) (((a:ℤ),(h:ℤ)) - 0) ≠ 0 := by
    rw [detNorm]; positivity
  obtain ⟨hi,hb,⟨_,_,hc⟩,_⟩ := count_and_geometry he
  rw [hi,hb,bdNorm d h a hd hh,detNorm,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hc
  rw [realz,bdNorm d h a hd hh, and_iff_right he]
  omega

lemma bdMin (d h a : ℕ) (hd : 0 < d) (hh : 0 < h) : 3 ≤ bd d h a := by
  have h1 := Nat.gcd_pos_of_pos_right a hh
  have h2 := Nat.gcd_pos_of_pos_right (max a d - min a d) hh
  unfold bd
  omega

end TriCount

namespace TriCount
open Finset

def start (a h y : ℕ) := a*y/h+1
def stop (d a h y : ℕ) := (d*(h-y)+a*y+h-1)/h
lemma left (a h y x : ℕ) (hh : 0<h) : start a h y ≤ x ↔ a*y < x*h :=
  Nat.div_lt_iff_lt_mul hh
lemma right (d a h y x : ℕ) (hh : 0<h) :
    x < stop d a h y ↔ x*h < d*(h-y)+a*y := by
  rw [stop, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hh,Nat.succ_mul]
  omega

lemma ordered (d a h y : ℕ) (hd : 0<d) (hy : y<h) : start a h y ≤ stop d a h y := by
  have hp := Nat.mul_pos hd (Nat.sub_pos_of_lt hy)
  have hh : 0<h := by omega
  have hq := Nat.div_mul_le_self (a*y) h
  exact (right d a h y (a*y/h) hh).mpr (by omega)

lemma ineq (d a h : ℕ) (hd : 0<d) (hh : 0<h) (x y : ℤ) :
    (x,y) ∈ interiorPoints 0 (d,0) (a,h) ↔
    (a:ℤ)*y < x*h ∧ 0 < y ∧ x*h < (d:ℤ)*(h-y)+a*y := by
  have hp : (0:ℝ) < (d:ℝ)*h := by positivity
  rw [mem_interior_origin]
  simp only [coords,embed,det,Int.cast_natCast,Int.cast_zero,Int.cast_mul,
    zero_mul,sub_zero, ← add_div, div_lt_iff₀ hp, lt_div_iff₀ hp,zero_mul,one_mul]
  rw [sub_pos, mul_comm (y:ℝ), mul_pos_iff_of_pos_left (by positivity : (0:ℝ)<d)]
  have hx : (x:ℝ)*h - a*y+d*y < d*h ↔ (x:ℝ)*h < d*((h:ℝ)-y)+a*y := by
    constructor <;> intro he <;> linarith
  rw [hx]
  norm_cast

lemma ineqNat (d a h : ℕ) (hd : 0<d) (hh : 0<h) (x y : ℕ) (hy : y<h) :
    ((x:ℤ),(y:ℤ)) ∈ interiorPoints 0 (d,0) (a,h) ↔
    start a h y ≤ x ∧ 0 < y ∧ x < stop d a h y := by
  rw [ineq d a h hd hh,left a h y x hh,right d a h y x hh,← Nat.cast_sub hy.le]
  norm_cast

end TriCount

namespace TriCount
open Finset

def line (d a h y : ℕ) : Finset Point :=
  (Ico (start a h y) (stop d a h y)).image (fun x : ℕ => ((x:ℤ),(y:ℤ)))
def pts (d a h : ℕ) : Finset Point := (Ico 1 h).biUnion (line d a h)

lemma pts_eq (d a h : ℕ) (hd : 0<d) (hh : 0<h) :
    (pts d a h : Set Point) = interiorPoints 0 (d,0) (a,h) := by
  ext ⟨x,y⟩
  simp only [mem_coe,pts,mem_biUnion,line,mem_image,mem_Ico]
  constructor
  · rintro ⟨j,⟨h1,h2⟩,i,⟨hi,hj⟩,he⟩
    rw [← he, ineqNat d a h hd hh i j h2]
    exact ⟨hi,h1,hj⟩
  · intro hm
    obtain ⟨h1,h2,h3⟩ := (ineq d a h hd hh x y).mp hm
    have hx : 0 < x := pos_of_mul_pos_left
      (lt_of_le_of_lt (by positivity : (0:ℤ) ≤ a*y) h1) (by positivity)
    have hy : y < h := by
      have hp : (0:ℤ) < d*((h:ℤ)-y) := by omega
      exact sub_pos.mp (pos_of_mul_pos_right hp (by positivity))
    lift x to ℕ using hx.le
    lift y to ℕ using h2.le
    have hy' : y < h := by exact_mod_cast hy
    obtain ⟨ha,hb,hc⟩ := (ineqNat d a h hd hh x y hy').mp hm
    exact ⟨y,⟨hb,hy'⟩,x,⟨ha,hc⟩,rfl⟩

lemma pts_sum (d a h : ℕ) (f : Point → ℤ) :
    ∑ p ∈ pts d a h, f p =
      ∑ y ∈ Ico 1 h, ∑ x ∈ Ico (start a h y) (stop d a h y), f (x,y) := by
  have hi : (↑(Ico 1 h) : Set ℕ).PairwiseDisjoint (line d a h) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,he⟩ := mem_image.mp hq
    exact hij (by simpa using (congrArg Prod.snd he).symm)
  rw [pts,sum_biUnion hi]
  apply sum_congr rfl
  intro y _
  rw [line,sum_image]
  intro i _ j _ he
  simpa using congrArg Prod.fst he

end TriCount

namespace TriCount
open Finset

def F (t : ℕ) := t*(t-1)/2
def G (t : ℕ) := t*(t-1)*(2*t-1)/6

lemma Fsum (t : ℕ) : (∑ x ∈ range t, (x:ℤ)) = F t := by
  have h (n : ℕ) : 2*(∑ x ∈ range n,x) = n*(n-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.mul_add,ih]
      cases n <;> simp <;> ring
  unfold F
  rw [← h,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  simp

lemma Gsum (t : ℕ) : (∑ x ∈ range t, (x:ℤ)^2) = G t := by
  have h (n : ℕ) : 6*(∑ x ∈ range n,x^2) = n*(n-1)*(2*n-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.mul_add,ih]
      cases n with
      | zero => norm_num
      | succ m =>
        rw [show 2*(m+1)-1 = 2*m+1 by omega,
          show 2*(m+1+1)-1 = 2*m+3 by omega]
        simp
        ring
  unfold G
  rw [← h,Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
  simp

lemma interval {u v : ℕ} (hu : u ≤ v) (f : ℕ → ℤ) :
    ∑ x ∈ Ico u v,f x = (∑ x ∈ range v,f x) - ∑ x ∈ range u,f x := by
  rw [eq_sub_iff_add_eq,add_comm,sum_range_add_sum_Ico _ hu]

end TriCount

namespace TriCount
open Finset
def area (p q r : Point) := det (q-p) (r-p)
lemma expand (p q r : Point) : area p q r ^ 2 =
    ((1) * (q.1^2) * (r.2^2)) +
    2 * ((p.1) * (q.1*q.2) * (r.2)) +
    ((p.1^2) * (q.2^2) * (1)) +
    2 * ((p.2) * (q.1) * (r.1*r.2)) +
    2 * ((p.1*p.2) * (q.2) * (r.1)) +
    ((p.2^2) * (1) * (r.1^2)) +
    (-2) * ((1) * (q.1*q.2) * (r.1*r.2)) +
    (-2) * ((p.1) * (q.2^2) * (r.1)) +
    (-2) * ((p.2) * (q.2) * (r.1^2)) +
    ((1) * (q.2^2) * (r.1^2)) +
    (-2) * ((p.2) * (q.1^2) * (r.2)) +
    (-2) * ((p.1*p.2) * (q.1*q.2) * (1)) +
    (-2) * ((p.2^2) * (q.1) * (r.1)) +
    2 * ((p.2) * (q.1*q.2) * (r.1)) +
    ((p.2^2) * (q.1^2) * (1)) +
    (-2) * ((p.1) * (q.1) * (r.2^2)) +
    (-2) * ((p.1^2) * (q.2) * (r.2)) +
    (-2) * ((p.1*p.2) * (1) * (r.1*r.2)) +
    2 * ((p.1) * (q.2) * (r.1*r.2)) +
    2 * ((p.1*p.2) * (q.1) * (r.2)) +
    ((p.1^2) * (1) * (r.2^2)) := by
  simp only [area,det,Prod.fst_sub,Prod.snd_sub]
  ring

def criterion (k x y xx xy yy : ℤ) :=
  (k*xx-x^2)*(k*yy-y^2) = (k*xy-x*y)^2

/-- Six times the centered moment determinant equals the cardinality times the sum of squared doubled areas over ordered triples. -/
lemma triple (s : Finset Point) :
    (s.card:ℤ) * (∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ s, area p q r ^ 2) =
    6 * (((s.card:ℤ)*(∑ p ∈ s, p.1^2)-(∑ p ∈ s, p.1)^2) *
      ((s.card:ℤ)*(∑ p ∈ s, p.2^2)-(∑ p ∈ s, p.2)^2) -
      ((s.card:ℤ)*(∑ p ∈ s, p.1*p.2)-(∑ p ∈ s, p.1)*(∑ p ∈ s, p.2))^2) := by
  simp only [expand, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_const, nsmul_eq_mul, mul_one, one_mul]
  have he : (∑ p ∈ s,(s.card:ℤ)*p.1*p.2) = (s.card:ℤ)*(∑ p ∈ s,p.1*p.2) := by
    simp only [mul_assoc,Finset.mul_sum]
  ring_nf
  rw [he]
  ring

lemma criterion_iff (s : Finset Point) (hn : 0 < s.card) :
    criterion s.card (∑ p ∈ s,p.1) (∑ p ∈ s,p.2) (∑ p ∈ s,p.1^2)
      (∑ p ∈ s,p.1*p.2) (∑ p ∈ s,p.2^2) ↔ CollinearSet ↑s := by
  have h := triple s
  have h0 : (s.card:ℤ) ≠ 0 := by positivity
  have hz : (∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ s, area p q r ^ 2) = 0 ↔ CollinearSet ↑s := by
    simp only [sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (area _ _ r)),
      sum_eq_zero_iff_of_nonneg (fun q _ => sum_nonneg (fun r _ => sq_nonneg (area _ q r))),
      sum_eq_zero_iff_of_nonneg (fun p _ => sum_nonneg (fun q _ => sum_nonneg
        (fun r _ => sq_nonneg (area p q r)))), sq_eq_zero_iff]
    rfl
  rw [← hz, ← mul_eq_zero_iff_left h0, h, mul_eq_zero, sub_eq_zero]
  norm_num [criterion]

end TriCount

namespace TriCount
open Finset

def pass (k d h a : ℕ) :=
    let rows := Finset.Ico 1 h
    let start := fun y : ℕ => a * y / h + 1
    let stop := fun y : ℕ => (d * (h - y) + a * y + h - 1) / h
    let rowSize := fun y : ℕ => (stop y : ℤ) - (start y : ℤ)
    let rowX := fun y : ℕ => (F (stop y) : ℤ) - (F (start y) : ℤ)
    let rowXX := fun y : ℕ => (G (stop y) : ℤ) - (G (start y) : ℤ)
    let sx := rows.sum rowX
    let sy := rows.sum (fun y => (y : ℤ) * rowSize y)
    let sxx := rows.sum rowXX
    let sxy := rows.sum (fun y => (y : ℤ) * rowX y)
    let syy := rows.sum (fun y => (y : ℤ) ^ 2 * rowSize y)
    decide (((k : ℤ) * sxx - sx ^ 2) * ((k : ℤ) * syy - sy ^ 2) =
      ((k : ℤ) * sxy - sx * sy) ^ 2)

lemma asRows (d a h : ℕ) (hd : 0 < d) (f : Point → ℤ) (g : ℕ → ℕ → ℕ → ℤ)
    (he : ∀ u v y : ℕ, u ≤ v →
      (∑ x ∈ Ico u v, f (x,y)) =
        g u v y) :
    ∑ p ∈ pts d a h, f p = ∑ y ∈ Ico 1 h,g (start a h y) (stop d a h y) y := by
  rw [pts_sum]
  apply sum_congr rfl
  intro y hy
  exact he _ _ _ (ordered d a h y hd (mem_Ico.mp hy).2)

lemma pass_iff {k d h a n : ℕ} (hd : 0 < d) (hh : 0 < h) (hk : 0 < k)
    (hr : realz n k 0 (d,0) (a,h)) :
    pass k d h a = true ↔ C 0 (d,0) (a,h) := by
  have hi := (count_and_geometry hr.1).1
  have hc : (pts d a h).card = k := by
    rw [← Set.ncard_coe_finset,pts_eq d a h hd hh,hi]
    exact hr.2.2
  rw [C,← hi,← pts_eq d a h hd hh, real_collinear_iff,
    ← criterion_iff _ (hc.symm ▸ hk),hc]
  unfold pass
  simp only [decide_eq_true_eq,criterion]
  have h1 := asRows d a h hd (fun p => p.1) (fun u v _ => (F v:ℤ)-F u)
    (fun u v y huv => by rw [interval huv,Fsum,Fsum])
  have h2 := asRows d a h hd (fun p => p.2) (fun u v y => (y:ℤ)*((v:ℤ)-u))
    (fun u v y huv => by simp [sum_const,Nat.cast_sub huv,mul_comm])
  have h3 := asRows d a h hd (fun p => p.1^2) (fun u v _ => (G v:ℤ)-G u)
    (fun u v y huv => by rw [interval huv,Gsum,Gsum])
  have h4 := asRows d a h hd (fun p => p.1*p.2) (fun u v y => (y:ℤ)*((F v:ℤ)-F u))
    (fun u v y huv => by simp only [← sum_mul]; rw [interval huv,Fsum,Fsum,mul_comm])
  have h5 := asRows d a h hd (fun p => p.2^2) (fun u v y => (y:ℤ)^2*((v:ℤ)-u))
    (fun u v y huv => by simp [sum_const,Nat.cast_sub huv,mul_comm])
  rw [h1,h2,h3,h4,h5]
  rfl

end TriCount

namespace TriCount
open Finset

def tally (n k : ℕ) (test : ℕ → ℕ → ℕ → Bool) : ℕ :=
  let D := 2*k+n-2
  ∑ d ∈ Nat.divisors D, ∑ a ∈ range (D/d),
    if decide (bd d (D/d) a = n) && test d (D/d) a then 1 else 0

lemma posSum {α : Type} (s : Finset α) (f : α → ℕ) :
    0 < ∑ x ∈ s, f x ↔ ∃ x ∈ s,0 < f x := by
  rw [Nat.pos_iff_ne_zero,ne_eq,sum_eq_zero_iff_of_nonneg (fun x _ => Nat.zero_le (f x))]
  push Not
  simp [Nat.pos_iff_ne_zero]

lemma tally_iff (n k : ℕ) (hn : 3 ≤ n) (test : ℕ → ℕ → ℕ → Bool) :
    0 < tally n k test ↔ ∃ d h a : ℕ, 0 < d ∧ 0 < h ∧ a < h ∧
      realz n k 0 (d,0) (a,h) ∧ test d h a = true := by
  let D := 2*k+n-2
  have hD : 0 < D := by unfold D; omega
  unfold tally
  simp only [posSum,mem_range]
  constructor
  · rintro ⟨d,hd,a,ha,ht⟩
    change d ∈ D.divisors at hd
    have hdp := Nat.pos_of_mem_divisors hd
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hh : 0 < D/d := Nat.zero_lt_of_lt ha
    refine ⟨d,D/d,a,hdp,hh,ha,?_⟩
    rw [realz_iff n k d _ a hdp hh]
    split at ht
    next h =>
      obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨⟨of_decide_eq_true hx, by unfold D at *; omega⟩,hy⟩
    next => omega
  · rintro ⟨d,h,a,hd,hh,ha,hr,ht⟩
    obtain ⟨hb,he⟩ := (realz_iff n k d h a hd hh).mp hr
    have hx : D = d*h := by unfold D; omega
    refine ⟨d,Nat.mem_divisors.mpr ⟨⟨h,hx⟩,hD.ne'⟩,a,?_⟩
    have hy : (2*k+n-2)/d = h := by change D/d = h; rw [hx,Nat.mul_div_cancel_left _ hd]
    simp [hy,hb,ht,ha]

end TriCount

namespace TriCount

theorem classify (n k : ℕ) (hk : 0 < k) :
    ((∃ p q r, realz n k p q r) ∧ ∀ p q r, realz n k p q r → C p q r) ↔
    3 ≤ n ∧ 0 < tally n k (fun _ _ _ => true) ∧
      tally n k (fun d h a => !(pass k d h a)) = 0 := by
  constructor
  · rintro ⟨⟨p,q,r,ht⟩,ha⟩
    obtain ⟨d,h,a,hd,hh,hl,hr,_⟩ := normal ht
    have hn : 3 ≤ n := (bdMin d h a hd hh).trans_eq ((realz_iff n k d h a hd hh).mp hr).1
    refine ⟨hn,(tally_iff n k hn _).mpr ⟨d,h,a,hd,hh,hl,hr,rfl⟩,?_⟩
    by_contra he
    obtain ⟨i,j,b,hi,hj,_,hs,hb⟩ := (tally_iff n k hn _).mp (Nat.pos_of_ne_zero he)
    have hp := (pass_iff hi hj hk hs).mpr (ha _ _ _ hs)
    simp [hp] at hb
  · rintro ⟨hn,he,hz⟩
    obtain ⟨d,h,a,_,_,_,hr,_⟩ := (tally_iff n k hn _).mp he
    refine ⟨⟨_,_,_,hr⟩,?_⟩
    intro p q r ht
    obtain ⟨i,j,b,hi,hj,hb,hs,hc⟩ := normal ht
    apply hc.mp
    apply (pass_iff hi hj hk hs).mp
    by_contra hbad
    have hp := (tally_iff n k hn (fun d h a => !(pass k d h a))).mpr
      ⟨i,j,b,hi,hj,hb,hs,by simp [hbad]⟩
    omega

end TriCount
