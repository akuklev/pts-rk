module Main where
import qualified Slice as S
import qualified Data.Map.Strict as M
import Control.Exception
import System.Environment
import Data.List (isPrefixOf)
children :: S.Derives -> [S.Derives]
children d = case d of
 S.Assumption _ _ -> []
 S.Arithmetic _ _ _ -> []
 S.Weaken _ _ _ a -> [a]
 S.Renaming _ _ _ a -> [a]
 S.Imp_intro _ _ _ a -> [a]
 S.Imp_elim _ _ _ a b -> [a,b]
 S.And_intro _ _ _ a b -> [a,b]
 S.And_left _ _ _ a -> [a]
 S.And_right _ _ _ a -> [a]
 S.Or_left _ _ _ a -> [a]
 S.Or_right _ _ _ a -> [a]
 S.Or_elim _ _ _ _ a b c -> [a,b,c]
 S.False_elim _ _ a -> [a]
 S.Classical _ _ -> []
 S.All_intro _ _ a -> [a]
 S.All_elim _ _ _ a -> [a]
 S.Ex_intro _ _ _ a -> [a]
 S.Ex_elim _ _ _ a b -> [a,b]
 S.Eq_reflexivity _ _ -> []
 S.Eq_subst _ _ _ _ a b -> [a,b]
safe d = catch (Right <$> evaluate (children d)) handler
 where handler (ErrorCall s) | "frontier:" `isPrefixOf` s = return (Left (takeWhile (/='\n') (drop 9 s)))
                            | otherwise = error s
main = do
 [arg] <- getArgs
 let limit = read arg :: Int
     walk n xs lost | n >= limit || null xs = print (n,length xs,M.toList lost)
     walk n (d:ds) lost = do
       r <- safe d
       case r of
        Right kids -> walk (n+1) (kids++ds) lost
        Left name -> walk n ds (M.insertWith (+) name (1::Int) lost)
 walk 0 [S.consistency0] M.empty
