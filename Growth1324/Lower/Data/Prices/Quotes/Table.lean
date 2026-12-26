module

public import Growth1324.Lower.Data.Prices.Quotes.Part000
public import Growth1324.Lower.Data.Prices.Quotes.Part001
public import Growth1324.Lower.Data.Prices.Quotes.Part002
public import Growth1324.Lower.Data.Prices.Quotes.Part003
public import Growth1324.Lower.Data.Prices.Quotes.Part004
public import Growth1324.Lower.Data.Prices.Quotes.Part005
public import Growth1324.Lower.Data.Prices.Quotes.Part006
public import Growth1324.Lower.Data.Prices.Quotes.Part007
public import Growth1324.Lower.Data.Prices.Quotes.Part008
public import Growth1324.Lower.Data.Prices.Quotes.Part009
public import Growth1324.Lower.Data.Prices.Quotes.Part010
public import Growth1324.Lower.Data.Prices.Quotes.Part011
public import Growth1324.Lower.Data.Prices.Quotes.Part012
public import Growth1324.Lower.Data.Prices.Quotes.Part013
public import Growth1324.Lower.Data.Prices.Quotes.Part014
public import Growth1324.Lower.Data.Prices.Quotes.Part015
public import Growth1324.Lower.Data.Prices.Quotes.Part016
public import Growth1324.Lower.Data.Prices.Quotes.Part017
public import Growth1324.Lower.Data.Prices.Quotes.Part018
public import Growth1324.Lower.Data.Prices.Quotes.Part019
public import Growth1324.Lower.Data.Prices.Quotes.Part020
public import Growth1324.Lower.Data.Prices.Quotes.Part021
public import Growth1324.Lower.Data.Prices.Quotes.Part022
public import Growth1324.Lower.Data.Prices.Quotes.Part023
public import Growth1324.Lower.Data.Prices.Quotes.Part024
public import Growth1324.Lower.Data.Prices.Quotes.Part025
public import Growth1324.Lower.Data.Prices.Quotes.Part026
public import Growth1324.Lower.Data.Prices.Quotes.Part027
public import Growth1324.Lower.Data.Prices.Quotes.Part028
public import Growth1324.Lower.Data.Prices.Quotes.Part029
meta import Growth1324.Shared.TableCommands

/-! The quotes, 32 a record. All parts. -/
@[expose] public section
set_option autoImplicit false
namespace Growth1324.Lower.Data.Quotes

noncomputable def all : Domino.Checker.Direct.Chart.Bank :=
  rawRoot% "raw/Growth1324/Lower/Data/Quotes/Last.bin" 1 30 Growth1324.Lower.Data.Quotes.part Domino.Checker.Direct.Chart.Bank.fork

end Growth1324.Lower.Data.Quotes
