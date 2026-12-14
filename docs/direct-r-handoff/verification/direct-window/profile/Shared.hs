module Main where
import qualified Slice as S
import qualified Data.Map.Strict as M
import qualified Data.IntMap.Strict as IM
import Data.IORef
import System.Mem.StableName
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
 [limitS,unfoldS] <- getArgs
 let limit=read limitS :: Int
     ceiling=read unfoldS :: Integer
 memo <- newIORef IM.empty
 seen <- newIORef (0::Int)
 lost <- newIORef (0::Integer)
 let walk d = do
       res <- safe d
       case res of
        Left _ -> modifyIORef' lost (+1) >> return 0
        Right kids -> do
          wh <- evaluate d
          name <- makeStableName wh
          saved <- readIORef memo
          let bucket = IM.findWithDefault [] (hashStableName name) saved
          case lookup name bucket of
           Just cost -> return cost
           Nothing -> do
             count<-readIORef seen
             if count>=limit then return 0 else do
               modifyIORef' seen (+1)
               costs<-mapM walk kids
               let result=min ceiling (1+sum costs)
               result `seq` modifyIORef' memo (IM.insertWith (++) (hashStableName name) [(name,result)])
               return result
 n<-walk S.consistency0
 u<-readIORef seen
 m<-readIORef lost
 print(n,u,m)
