; Canon highlights, with Zed capture names. In Zed the last matching
; pattern wins, so general patterns come first. Names you define (words,
; definitions, statement labels) share one colour, English text (meanings,
; quotes) another.

(identifier) @variable

(comment) @comment

[
  "use"
  "def"
  "prem"
  "clm"
  "rfte"
  "qstn"
  "rule"
  "obj"
  "unl"
  "pref"
  "from"
  "over"
  "every"
  "some"
  "count"
] @keyword

[
  "not"
  "and"
  "or"
] @keyword.operator

[
  "ought"
  "may"
  "always"
  "chance"
  "given"
] @function.builtin

[
  "=>"
  "="
  "<"
  "<="
  ">"
  ">="
  "+"
  "-"
  "*"
  "->"
  "\\"
] @operator

[
  "("
  ")"
  "["
  "]"
] @punctuation.bracket

[
  ":"
  ":="
  ","
  "."
] @punctuation.delimiter

(label) @function
(reading [(label) (identifier)] @attribute)

(declaration name: (identifier) @function)
(definition name: (identifier) @function)
(use word: (identifier) @function)
(exception rule: (identifier) @function)
(binder variable: (identifier) @variable.parameter)

(type_variable) @type
(primitive_type) @type.builtin

[
  (meaning)
  (quote)
  (path)
] @string

[
  (number)
  (percentage)
] @number
