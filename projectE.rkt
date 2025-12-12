;; Westmont College Fall 2025
;; CS 105 Programming Languages
;;
;; Assistant Professor Mike Ryu <mryu@westmont.edu>
;; Davis Peterson <davpeterson@westmont.edu>
;;
;; Project E (Behami v1 - Alternate)


#lang plait

(print-only-errors #t)

(require (typed-in racket [number->string : (Number -> String)]
                          [symbol? : ('a -> Boolean)]
                          [number? : ('a -> Boolean)]))

#|==============================|#
#| Convenience Data Definitions |#
#|==============================|#

;; Environment is a map of Symbol : BVal
(define-type-alias BEnv (Hashof Symbol BVal))

;; Empty Environment
(define mt-env (hash empty))

;; Numeric Binary Operation map
(define num-biops (hash
                   (list
                    (pair '+ +)
                    (pair '* *)
                    (pair '- -)
                    (pair '/ /))))

;; Relational Binary Operations
(define rel-biops (hash
                   (list
                    (pair '=? =)
                    (pair '<? <)
                    (pair '>? >))))

;; Logical Binary Operations
;; (define logic-biops ....)

;; Reserved Symbols prohibited from being used as a variable name
(define reserved-syms '(+ - * / =? <? >? && || ! if let lets λ T F))

#|=================================|#
#| Behami v1 Core Data Definitions |#
#|=================================|#

;; Behami v1 Core Expressions
(define-type BCore
  [numCE (n : Number)]
  [boolCE (b : Boolean)]
  [biopCE (op : Symbol) (left : BCore) (right : BCore)]
  [andCE (left : BCore) (right : BCore)]
  [orCE (left : BCore) (right : BCore)]
  [condCE (test : BCore) (then : BCore) (else : BCore)]
  [varCE (name : Symbol)]
  [letCE (var : Symbol) (value : BCore) (body : BCore)]
  [letsCE (args : (Listof (Symbol * BCore))) (body : BCore)]
  [lamCE (var : (Listof Symbol)) (body : BCore)]
  [appCE (fun : BCore) (arg : (Listof BCore))])

;; Value Types
(define-type BVal
  [numV (v : Number)]
  [boolV (v : Boolean)]
  [closV (v : (Listof Symbol)) (b : BCore) (bv : BEnv)])

#|=========================|#
#| Simple Helper Functions |#
#|=========================|#

;; This function is checks if a symbol is a reserved symbol
(define (reserved-id? s)
    (res-id-helper s reserved-syms))

;; This function checks if a symbol is a binary operation
(define (binary-op? s)
  (let ([r1 (hash-ref num-biops s)]
        [r2 (hash-ref rel-biops s)])
    (or (not (none? r1)) (not (none? r2)) (symbol=? s '&&) (symbol=? s '||))))

;; This function is a helper function for reserved-id?, performing the heavy lifting
(define (res-id-helper [s : Symbol] [l : (Listof Symbol)])
  (if (empty? l)
      #f
      (or (symbol=? s (first l)) (res-id-helper s (rest l)))))

;; This function evaluates a boolean decision. Like Scheme, It will evaluate to #t unless (boolV #f)
(define (boolean-decision v)
  (type-case BVal v
    [(boolV b) (if b #t #f)]
    [else (error 'boolean-decision "expected operand to be a boolean")]))

#|===================================|#
#| Binary Operation Helper Functions |#
#|===================================|#

;; This function performs all binary operations s on v1 and v2
(define (biop s v1 v2)
  (type-case BVal v1
    [(numV n1)
     (type-case BVal v2
       [(numV n2) (let ([r1 (hash-ref num-biops s)])
                    (if (none? r1)
                        (let ([r2 (hash-ref rel-biops s)])
                              (boolV ((some-v r2) n1 n2)))
                        (if (and (symbol=? s '/) (= n2 0))
                            (error 'biop "divide by zero")
                            (numV ((some-v r1) n1 n2)))))]
       [else (error '+ "expected RHS to be a number")])]
    [else (error '+ "expected LHS to be a number")]))

#|========================================|#
#| Behami v1 Interpreter Helper Functions |#
#|========================================|#

;; This function takes in an old BEnv and extends it by adding a new Symbol and its BVal
(define (extend [be : BEnv] [s : Symbol] [b : BVal])
  (hash-set be s b))

#|
(define (extend [be : BEnv] [s : Symbol] [b : BVal])
  (if (not (none? (hash-ref be s)))
           (error 'extend "duplicate parameter initialization")
           (hash-set be s b)))
|#

;; This function takes in Symbol and a BEnv and returns the BVal bound to the Symbol
(define (lookup [s : Symbol] [be : BEnv])
  (let ([b (hash-ref be s)])
      (if (none? b)
          (error 'lookup "unbound identifier")
          (some-v b))))

;; This function performs the extend function for a list of symbols and values
(define (mass-extend [be : BEnv] [sl : (Listof Symbol)] [bl : (Listof BVal)])
  (let ([sle (empty? sl)]
        [ble (empty? bl)])
    (if (or sle ble)
        (if (and sle ble)
            be
            (error 'function "arity mismatch"))
        (mass-extend (extend be (first sl) (first bl)) (rest sl) (rest bl)))))

;; This function performs the extend function for a list of pairs of symbols and values
(define (mass-pair-extend [be : BEnv] [l : (Listof (Symbol * BCore))])
  (if (empty? l)
      be
      (let ([p (first l)])
        (mass-pair-extend (extend be (fst p) (interp (snd p) be)) (rest l)))))

;; This function performs interp on a list of BCore expressions
(define (mass-interp [al : (Listof BCore)] [nv : BEnv])
  (if (empty? al)
      empty
      (cons (interp (first al) nv) (mass-interp (rest al) nv))))

;; This function converts a list of S-Exp to a list of Symbol
(define (s-exp-list->symbol-list [l : (Listof S-Exp)]) : (Listof Symbol)
  (if (empty? l)
      empty
      (let ([s (s-exp->symbol (first l))])
        (if (reserved-id? s)
            (error 'variable
                   (string-append "cannot use a reserved symbol '"
                                  (string-append (symbol->string s) "as a variable")))
            (cons s (s-exp-list->symbol-list (rest l)))))))

;; This function parses a series of Behami expressions for the s-exp `(ANY ...)
(define (mass-parse [ls : (Listof S-Exp)]) : (Listof BCore)
  (if (empty? ls)
      empty
      (cons (parse (first ls)) (mass-parse (rest ls)))))

;; This is a helper function to parse the list of variables for lets
(define (mass-pair-parse [lp : (Listof S-Exp)])
  (if (empty? lp)
      empty
      (let ([fp (s-exp->list (first lp))])
        (cons (pair (s-exp->symbol (first fp)) (parse (second fp))) (mass-pair-parse (rest lp))))))

#|=======================|#
#| Behami v1 Interpreter |#
#|=======================|#

;; Evaluator (intepreter) of Behami's AST
(define (interp [bc : BCore] [nv : BEnv]) : BVal
  (type-case BCore bc
    [(numCE n) (numV n)]
    [(boolCE b) (boolV b)]
    [(lamCE v b) (closV v b nv)]
    [(biopCE s l r) (biop s (interp l nv) (interp r nv))]
    [(andCE l r) (boolV (and (boolean-decision (interp l nv)) (boolean-decision (interp r nv))))]
    [(orCE l r) (boolV (or (boolean-decision (interp l nv)) (boolean-decision (interp r nv))))]
    [(condCE c t e) (if (boolean-decision (interp c nv))
                      (interp t nv)
                      (interp e nv))]
    [(varCE s) (lookup s nv)]
    [(letCE s v b) (interp b (extend nv s (interp v nv)))]
    [(letsCE a b) (interp b (mass-pair-extend nv a))]
    [(appCE f a) (let ([fv (interp f nv)]
                       [av (mass-interp a nv)])
                   (type-case BVal fv
                     [(closV v b c) (interp b (mass-extend c v av))]
                     [else (error 'interp "cannot be applied as function")]))]))

;; Parser for Behami language, parses an S-Exp to AST
(define (parse [s : S-Exp]) : BCore
  (cond
    [(s-exp-number? s)
     (numCE (s-exp->number s))]
    [(s-exp-symbol? s) (if (symbol=? (s-exp->symbol s) 'T)
                           (boolCE #t)
                           (if (symbol=? (s-exp->symbol s) 'F)
                               (boolCE #f)
                               (varCE (s-exp->symbol s))))]
    [(s-exp-list? s)
     (let ([l (s-exp->list s)])
       (cond
         [(s-exp-match? `(&& ANY ANY) s)
          (andCE (parse (second l)) (parse (third l)))]
         [(s-exp-match? `(|| ANY ANY) s)
          (orCE (parse (second l)) (parse (third l)))]
         [(s-exp-match? `(if ANY ANY ANY) s)
          (condCE (parse (second l))(parse (third l)) (parse (fourth l)))]
         [(s-exp-match? `(let {SYMBOL ANY} ANY) s)
          (letCE (let [(v (s-exp->symbol (first (s-exp->list (second l)))))]
                   (if (reserved-id? v)
                       (error 'variable
                              (string-append "cannot use a reserved symbol '"
                              (string-append (symbol->string v) " as a variable")))
                       v))
                 (parse (second (s-exp->list (second l))))
                 (parse (third l)))]
         [(s-exp-match? `(lets {{SYMBOL ANY} ...} ANY) s)
          (letsCE (mass-pair-parse (s-exp->list (second l))) (parse (third l)))]
         [(s-exp-match? `(λ {SYMBOL ...} ANY) s)
          (lamCE (s-exp-list->symbol-list (s-exp->list (second l))) (parse (third l)))]
         [(and (s-exp-match? `(SYMBOL ANY ANY) s) (binary-op? (s-exp->symbol (first l))))
          (biopCE (s-exp->symbol (first l)) (parse (second l)) (parse (third l)))]
         [(and (s-exp-match? `(SYMBOL ANY) s) (reserved-id? (s-exp->symbol (first l))))
          (parse (desugar s))]
         [(and (not (empty? l)) (s-exp-match? `(ANY ...) s))
          (if (if (s-exp-symbol? (first l)) (not (reserved-id? (s-exp->symbol (first l))))
                  (not (s-exp-number? (first l))))
           (appCE (parse (first l)) (mass-parse (rest l)))
           (error 'parse "cannot be applied as function"))]
         [else (error 'parse "not a valid behami expression")]))]))

;; desugar
(define (desugar [cs : S-Exp]) : S-Exp
  (if (s-exp-list? cs)
      (let ([l (s-exp->list cs)])
        (cond
          [(s-exp-match? `{- ANY} cs) `{* ,(second l) -1}]
          [(s-exp-match? `{! ANY} cs) `(if ,(second l) F T)]
          [(empty? l) `{}]
          [else (error 'desugar "not a valid behami expression")]))
      (error 'desugar "not a valid behami expression")))

;; Top-level Behami interpreter that returns a BVal
(define (behami [s : S-Exp]) : BVal
  (interp (parse s) mt-env))

;; Serializes the BVal to a string for easy testing
(define (bval->string [bv : BVal]) : String
  (type-case BVal bv
    [(numV n) (number->string n)]
    [(boolV b) (if b "TRUE" "FALSE")]
    [(closV v b c) "#<procedure>"]))
