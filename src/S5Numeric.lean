import Conjectures.Erdos.Oai14Beal.CyclicPart01
/- Numerical certificate for the fourfold slope at 5, adapted from the
OpenAI/math Cyclic.FiberNumbers proof at 4 and checked by the Lean kernel.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
-/
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option autoImplicit false
set_option exponentiation.threshold 500
namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Shape Numerics

lemma valid337AuxFive : four.Valid 5 0.56758 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap]
  · norm_num
  · norm_num
  · exact (P.le (P.mul (P.natCast 2) (P.sci 56758 true 5)) (P.add (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.sqrt (P.natCast 21) ⟨⟨5809104830302066066028452100675,1267650600228229401496703205376⟩,⟨5809104830302066066028452100676,1267650600228229401496703205376⟩⟩ rfl) (P.sqrt (P.natCast 8) ⟨⟨3585457342386312954798844046557,1267650600228229401496703205376⟩,⟨3585457342386312954798844046558,1267650600228229401496703205376⟩⟩ rfl) rfl) (P.sqrt (P.mul (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) rfl) (P.sub (P.natCast 2) (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) rfl))) ⟨⟨1242038857076794785621745717070,1267650600228229401496703205376⟩,⟨1242038857076794785621745717071,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 21) (P.natCast 8) rfl) P.one) rfl) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl) (P.natCast 2) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.div (P.sqrt (P.natCast 21) ⟨⟨5809104830302066066028452100675,1267650600228229401496703205376⟩,⟨5809104830302066066028452100676,1267650600228229401496703205376⟩⟩ rfl) (P.sqrt (P.natCast 8) ⟨⟨3585457342386312954798844046557,1267650600228229401496703205376⟩,⟨3585457342386312954798844046558,1267650600228229401496703205376⟩⟩ rfl) rfl)) (P.sqrt (P.mul (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) rfl) (P.sub (P.natCast 2) (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) rfl))) ⟨⟨1242038857076794785621745717070,1267650600228229401496703205376⟩,⟨1242038857076794785621745717071,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 21) (P.natCast 8) rfl) P.one) rfl)) rfl)

end OAI.NumberTheory.Beal.Cyclic.Fiber

